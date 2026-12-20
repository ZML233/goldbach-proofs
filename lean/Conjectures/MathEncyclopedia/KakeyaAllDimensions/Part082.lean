import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part070
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part071
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part073

noncomputable section WrapFile1354
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFieldGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFieldSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFieldSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFieldSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFieldThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance composeTensorFieldThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_trilinear_holder_of_coordinates {S : Set (EuclideanSpace ℝ I)} {α C : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (t : S → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (hRn : ∀ i j k, ‖R i j k‖ ≤ C)
    (hRv : ∀ i j k (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i j k) x =
      t x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = t x) ∧ ‖P‖ ≤ (Fintype.card I : ℝ)^3*C := by
  let N := (Fintype.card I : ℝ)^3*C
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply trilinear_norm_le_of_coordinate_bound
    intro i j k
    rw [← hRv i j k x, ← Real.norm_eq_abs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hRn i j k)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^3*(C*dist x y^α) := by
        apply trilinear_norm_le_of_coordinate_bound
        intro i j k
        simp only [sub_apply]
        rw [← hRv i j k x, ← hRv i j k y, ← Real.norm_eq_abs]
        exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k) (Real.rpow_nonneg dist_nonneg α))
      _ = N*dist x y^α := by dsimp only [N]; ring
  let P : S →ᵇ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα P hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα P hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN hn) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_composition_bound_nonneg {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ 8*c*d^3 + 12*b*e*d + 2*a*f := by positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_chain_linear_bound {d D H T J K L A B R S : ℝ}
    (hd : 0 ≤ d) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hD : D ≤ A*R) (hH : H ≤ B*R) (hT : T ≤ B*S) :
    d*(8*T*J^3+12*H*K*J+2*D*L) ≤
      (d*(8*B*J^3+12*B*K*J+2*A*L)+1)*(R+S) := by
  calc
    _ ≤ d*(8*(B*(R+S))*J^3+12*(B*(R+S))*K*J+2*(A*(R+S))*L) := by
      gcongr
      · exact hT.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      · exact hH.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      · exact hD.trans (mul_le_mul_of_nonneg_left (by linarith) hA)
    _ ≤ _ := by nlinarith

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_third_composition {u : (EuclideanSpace ℝ I) → ℝ} {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)}
    (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  exact h₂.continuous_fderiv one_ne_zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def thirdBasisComponent {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
  holderThirdComposeComponent (X := S) (E := (EuclideanSpace ℝ I)) hα D H T J K L
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thirdBasisComponent_norm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) :
    ‖thirdBasisComponent hα D H T J K L i j k‖ ≤
      8*‖T‖*‖J‖^3+12*‖H‖*‖K‖*‖J‖+2*‖D‖*‖L‖ :=
  holderThirdComposeComponent_norm_le (X := S) (E := (EuclideanSpace ℝ I)) hα D H T J K L
    (by simp) (by simp) (by simp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thirdBasisComponent_value {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) (x : S) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (thirdBasisComponent hα D H T J K L i j k) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single i 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single j 1)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single j 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (EuclideanSpace.single i 1))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_third_holder_of_chain_formula {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (t : S → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) (ht : Continuous t)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (heq : ∀ (x : S) (q v w : (EuclideanSpace ℝ I)), t x q v w =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x q) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x q v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x q w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x q) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x v w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x q v w)) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = t x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  let C := 8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖
  have hC : 0 ≤ C := third_composition_bound_nonneg
    (norm_nonneg D) (norm_nonneg H) (norm_nonneg T) (norm_nonneg J) (norm_nonneg K) (norm_nonneg L)
  let R : I → I → I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α := thirdBasisComponent hα D H T J K L
  have hRn (i j k : I) : ‖R i j k‖ ≤ C :=
    thirdBasisComponent_norm hα D H T J K L i j k
  have hRv (i j k : I) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i j k) x =
      t x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
    exact (thirdBasisComponent_value hα D H T J K L i j k x).trans
      (heq x _ _ _).symm
  exact exists_trilinear_holder_of_coordinates (I := I) hα hC t ht R hRn hRv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_composed_third_holder {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : (EuclideanSpace ℝ I) → ℝ} {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
      ‖P‖ ≤ (Fintype.card I : ℝ)^3 *
        (8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖) := by
  apply exists_third_holder_of_chain_formula hα _
    ((continuous_third_composition hu hG).comp continuous_subtype_val) D H T J K L
  intro x q v w
  rw [hD, hH, hT, hJ, hK, hL]
  exact third_fderiv_comp hu.contDiffAt hG.contDiffAt q v w

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1354

noncomputable section WrapFile1359
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFieldGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFieldSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFieldSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFieldSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFieldThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdChartFieldThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_chart_jet_holders {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    (hSc : Convex ℝ S) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) := h₂.fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hS hSc hdiam _
    (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K, hK⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hS hSc hdiam _
    (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L, hL⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hS hSc hdiam _ h₃ hα hα1
  exact ⟨J, K, L, hJ, hK, hL⟩

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_original_jet_holders
    {Ω K S : Set (EuclideanSpace ℝ I)} {hΩK : Ω ⊆ K} {α M : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hS : IsOpen S) (hSc : Convex ℝ S)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hM : 0 ≤ M) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ M)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ M*‖x-y‖)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (u : (EuclideanSpace ℝ I) → ℝ)
    (hU₁ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU₂ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) :
    ∃ (D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (H : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
      (T' : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x)) ∧
      (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x)) ∧
      (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x)) ∧
      ‖D‖ ≤ max 1 M*‖U‖ ∧ ‖H‖ ≤ max 1 (M^α)*‖U‖ ∧ ‖T'‖ ≤ max 1 (M^α)*‖T‖ := by
  obtain ⟨D, hD, hDn⟩ := U.exists_chart_first_holder hS hSc hG hGK hGΩ hM hDG hα hα1 hdiam
  obtain ⟨H, hH, hHn⟩ := U.exists_chart_second_holder hG.continuous hGK hM hLip hα
  let g : closure S → K := fun x => ⟨G x, hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hgLip (x y : closure S) : dist (g x) (g y) ≤ M*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using hLip x x.property y y.property
  obtain ⟨T', hT', hTn⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα T g hg hM hgLip
  exact ⟨D, H, T', fun x => (hD x).trans (hU₁ _), fun x => (hH x).trans (hU₂ _),
    fun x => (hT' x).trans (hT _), hDn, hHn, hTn⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_chart_third_holder
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x) ∧
        ‖P‖ ≤ C*(‖U‖+‖T‖) := by
  obtain ⟨J, J₂, J₃, hJ, hJ₂, hJ₃⟩ := exists_fixed_chart_jet_holders
    hcompact hSc.closure hdiam hG hα hα1
  obtain ⟨M₀, hM₀⟩ := hcompact.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let M := max 1 M₀
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans (le_max_right _ _)
  have hLip (x) (hx : x ∈ closure S) (y) (hy : y ∈ closure S) :
      ‖G x-G y‖ ≤ M*‖x-y‖ := hSc.closure.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hG.differentiable (by norm_num) z) hDG hy hx
  let A := max 1 M
  let B := max 1 (M^α)
  let C := (Fintype.card I : ℝ)^3*(8*B*‖J‖^3+12*B*‖J₂‖*‖J‖+2*A*‖J₃‖)+1
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro U u hu hU₁ hU₂ T hT
  obtain ⟨D, H, T', hD, hH, hT', hDn, hHn, hTn⟩ := exists_chart_original_jet_holders
    U hS hSc (hG.of_le (by norm_num)) hGK hGΩ hM hDG hLip hα hα1 hdiam u hU₁ hU₂ T hT
  obtain ⟨P, hP, hPn⟩ := exists_composed_third_holder hα hu (hG.of_le (by norm_num))
    D H T' J J₂ J₃ hD hH hT' hJ hJ₂ hJ₃
  refine ⟨P, hP, hPn.trans ?_⟩
  exact third_chain_linear_bound (by positivity) (norm_nonneg J) (norm_nonneg J₂)
    (norm_nonneg J₃) hA hB (norm_nonneg U) (norm_nonneg T) hDn hHn hTn

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1359

noncomputable section WrapFile0674
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combined_fiber_energy_localized_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηpos : ∀ z, 0 ≤ η z)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hcommon : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 →
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 → OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hfaceA : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) A B u z) ≤
        (n + 1 : ℕ) * ε * G * W := by
  let S := (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}
  let P := spatialPencilEnergyDensity e B u
  let D := fun x => OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)
  let J := fun x => OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)
  let U := fun x => u x * (A x 0 0).re
  have hbox : MeasurableSet (euclideanCoordinates c ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet
  have hS : MeasurableSet S := hbox.inter (isOpen_lt hr.continuous continuous_const).measurableSet
  have hb : Bornology.IsBounded S := (isBounded_euclidean_cell c a b).subset inter_subset_left
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hP : Continuous P := continuous_spatialPencilEnergyDensity e hB hu
  have hD : Continuous D := by
    simpa only [D] using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hJ : Continuous J := continuous_current_pairing e hA.continuous hu
  have hU : Continuous U := hu.continuous.mul (continuous_current_mass hA.continuous)
  have hΔ : Continuous (fun x => Laplacian.laplacian η (timeProjection n s x)) :=
    (continuous_time_laplacian e he hη).comp (timeProjection n s).continuous
  have hηc : Continuous (fun x => η (timeProjection n s x)) :=
    hη.continuous.comp (timeProjection n s).continuous
  have hIP : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) * P x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hP)
  have hIU : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) * U x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hU)
  have hID : IntegrableOn (fun x => η (timeProjection n s x) * D x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hD)
  have hIJ : IntegrableOn (fun x => η (timeProjection n s x) * J x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hJ)
  have hgreen := current_time_test_localized_bound e he c a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hε hG hW hboundary hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) -
    ∫ x in S, η (timeProjection n s x) * J x‖ ≤ (n + 1 : ℕ) * ε * G * W at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) =
      ∫ x in S, η (timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_localized e he c a b hab
      hr hu hB hη hreg hcommon hspatial hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    by_cases hz : η (timeProjection n s x) = 0
    · simp only [hz, zero_mul]
    · dsimp only [D]
      rw [hBdet x hx hz, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (timeProjection n s x) * D x) ≤
      ∫ x in S, η (timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    by_cases hz : η (timeProjection n s x) = 0
    · simp only [hz, zero_mul, mul_zero, le_refl]
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx hz) x
      (hDpos x hx hz) hlam (hequation x hx hz) (hann x hx hz)
    change lam⁻¹ * (η (timeProjection n s x) * D x) ≤ η (timeProjection n s x) * J x
    calc
      _ = η (timeProjection n s x) * (lam⁻¹ * D x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (hηpos _)
  have hsplit : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) =
      -(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) +
        lam⁻¹ * (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) := by
    calc
      _ = ∫ x in S, -(Laplacian.laplacian η (timeProjection n s x) * U x) +
          lam⁻¹ * (Laplacian.laplacian η (timeProjection n s x) * P x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [combinedEnergyDensity, U, P]
        ring
      _ = _ := by
        have hiu : IntegrableOn (fun x => -(Laplacian.laplacian η (timeProjection n s x) * U x)) S :=
          hIU.neg
        have hip : IntegrableOn (fun x => lam⁻¹ * (Laplacian.laplacian η (timeProjection n s x) * P x)) S :=
          hIP.const_mul lam⁻¹
        rw [integral_add hiu hip, integral_neg, integral_const_mul]
  have hfull : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) ≤ (n + 1 : ℕ) * ε * G * W := by
    rw [hsplit, henergy]
    have hnorm := reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)) ≤ _
  rw [← integral_set_time_weight hS _ hIF]
  exact hfull

end OAI.Analysis.PDE.Green
end
end WrapFile0674

noncomputable section WrapFile0675
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalCutoffConstant {d k : ℕ} (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : ℝ :=
  Classical.choose (exists_uniform_physical_weighted_cutoff_bound c)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCutoffConstant_nonneg {d k : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : 0 ≤ physicalCutoffConstant c :=
  (Classical.choose_spec (exists_uniform_physical_weighted_cutoff_bound c)).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalPropagationDomain (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {x | (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) ∧
    physicalFullDefining d a x < 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_combined_energy_weak_bound {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (e : Fin 3 → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (a : ℝ) (ha : 0 < a)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hAp : ∀ (j : Fin (d + 1)) x, A (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = A x)
    (hdiv : ∀ x ∈ physicalPropagationDomain d a, ∀ j,
      OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBp : ∀ (j : Fin (d + 1)) x, B (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = B x)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = u x)
    (hcommon : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ physicalPropagationDomain d a, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ physicalPropagationDomain d a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ physicalPropagationDomain d a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ physicalPropagationDomain d a,
      OAI.OLinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (A x 0 0).re)
    (hann : ∀ x ∈ physicalPropagationDomain d a, OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ physicalPropagationDomain d a, OAI.OLinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖energyComplexTime z‖ ∧ ‖energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u z) ≤
      (d + 2 : ℕ) * ε * G * physicalCutoffConstant b * ∫ z, η z := by
  let T := energyComplexTime '' tsupport η
  have hT : IsCompact T := hηs.image (by unfold energyComplexTime; fun_prop)
  have hTann : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4 := by
    rintro τ ⟨z, hz, rfl⟩
    exact hηann z hz
  obtain ⟨R, hR, hReq, hRneg, hRnonpos, hRreg⟩ :=
    exists_physical_joint_regular_extension (d := d) a ha hT (fun τ hτ => (hTann τ hτ).1.le)
  obtain ⟨L, hL, hLs⟩ := exists_time_test_box hηs
  let lo := physicalTimeBoxLower c L
  let hi := physicalTimeBoxUpper c L
  let r := fun x => R (fullPhysicalProjection d x)
  let S := (euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r x < 0}
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (fullPhysicalProjection d).contDiff
  have hbox : MeasurableSet (euclideanCoordinates c ⁻¹' Icc lo hi) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet
  have hTmem (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : timeProjection (d + 1) 3 x ∈ tsupport η) : (fullPhysicalProjection d x).1 ∈ T := by
    rw [fullPhysicalProjection_fst]
    exact mem_image_of_mem energyComplexTime hx
  have hactive (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S)
      (hz : timeProjection (d + 1) 3 x ∈ tsupport η) : x ∈ physicalPropagationDomain d a := by
    exact ⟨hTann _ (hTmem x hz), (hRneg _ (hTmem x hz) _).mp hx.2⟩
  have hbound (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x ≤ 0) :
      ‖(fullPhysicalProjection d x).2‖ ≤ 28 := by
    have ht := hTann _ (hTmem x hz)
    have hraw := (hRnonpos _ (hTmem x hz) _).mp hx
    have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a (fullPhysicalProjection d x).1
      (fullPhysicalProjection d x).2 ha ht.1.le (hraw.trans (by norm_num))
    linarith
  have hboundary' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hxT : (fullPhysicalProjection d x).1 ∈ T) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G :=
    physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G hboundary hxT hx
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hxT : (fullPhysicalProjection d x).1 ∈ T
    · refine Or.inl ⟨(hboundary' x hxT hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (time_test_eventually_zero_of_notMem (Subset.refl T) hxT)
  have hdiv' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S) :
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : timeProjection (d + 1) 3 x ∈ tsupport η
    · exact Or.inl (hdiv x (hactive x hx hz))
    · exact Or.inr (time_test_zero_off_tsupport hz)
  have hW : ∀ j : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc lo hi,
      normalCutoffWeight (r x) j * ‖η (timeProjection (d + 1) 3 x)‖) ≤
      physicalCutoffConstant b * ∫ z, ‖η z‖ :=
    (Classical.choose_spec (exists_uniform_physical_weighted_cutoff_bound b)).2
      a ha T (fun τ hτ => ⟨(hTann τ hτ).1.le, (hTann τ hτ).2.le⟩)
      R hR.continuous hReq hRneg _ hbox (isBounded_euclidean_cell c lo hi)
      (physicalTimeBox_fiber_subset c b L) η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηs) (Subset.refl T)
  have hfaceA : CompatibleCellFaces c lo hi r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection (d + 1) 3 x))) := by
    apply physical_time_box_secondGreen_faces c L R η hLs hbound _ u _ hup
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_time_box_cofactor_faces c L R η hLs hbound e B u hBp hup
  have hweak := combined_fiber_energy_localized_weak_bound e he c lo hi
    (physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x
      (hBpos x (hactive x hx (laplacian_nonzero_mem_tsupport hz)))
      (hDpos x (hactive x hx (laplacian_nonzero_mem_tsupport hz))).posSemidef ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hxT : (fullPhysicalProjection d x).1 ∈ T
      · exact Or.inl ⟨fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hxT hx⟩
      · exact Or.inr (time_test_eventually_zero_of_notMem (Subset.refl T) hxT))
    hfaceA hfaceC
  have heq := physicalTimeBox_weak_energy_eq c b L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem energyComplexTime hz) q) e lam A B u
  change (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
    ((euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r x < 0}) A B u z) ≤
      (d + 2 : ℕ) * ε * G * (physicalCutoffConstant b * ∫ z, ‖η z‖) at hweak
  rw [heq] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak

end OAI.Analysis.PDE.Green
end
end WrapFile0675

noncomputable section WrapFile1836
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

namespace Inst_coefficientJetFirstGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance coefficientJetFirstGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
end Inst_coefficientJetFirstGroup
open scoped Inst_coefficientJetFirstGroup
namespace Inst_coefficientJetFirstSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance coefficientJetFirstSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
end Inst_coefficientJetFirstSpace
open scoped Inst_coefficientJetFirstSpace
namespace Inst_coefficientJetSecondGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance coefficientJetSecondGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
end Inst_coefficientJetSecondGroup
open scoped Inst_coefficientJetSecondGroup
namespace Inst_coefficientJetSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance coefficientJetSecondSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
end Inst_coefficientJetSecondSpace
open scoped Inst_coefficientJetSecondSpace
namespace Inst_coefficientJetThirdGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance coefficientJetThirdGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
end Inst_coefficientJetThirdGroup
open scoped Inst_coefficientJetThirdGroup
namespace Inst_coefficientJetThirdSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance coefficientJetThirdSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
end Inst_coefficientJetThirdSpace
open scoped Inst_coefficientJetThirdSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientJetMatrixDGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientJetMatrixDSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moore_coefficient_jet {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ,
      ContDiff ℝ 1 g ∧ g =ᶠ[𝓝 x₀] (fun x => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) ∧
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
          (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = g x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ g x) := by
  obtain ⟨r, hr, C, hC, hh⟩ := moore_third_derivative_holder hn hα hα1 u f hu hf x₀ hPDE hPD
  have hHess : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H, hH, _, hHeq, V, D, hV, hD⟩ := exists_C1_holder_extension
    (fderiv ℝ (fderiv ℝ u)) x₀ hHess.contDiffAt hr hα.le hα1.le hC.le hh
  let G := fun T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ =>
    OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots T)
  have hG : ContDiff ℝ 2 G :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 2).comp (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff
  obtain ⟨A, DA, hA, hDA⟩ := exists_C1_holder_composition hα.le H hH G hG V D hV hD
  refine ⟨G ∘ H, (hG.of_le (by norm_num)).comp hH, ?_, A, DA, hA, hDA⟩
  filter_upwards [hHeq] with x hx
  change G (H x) = _
  rw [hx]
  rfl

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1836

noncomputable section WrapFile1837
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFirstGroup (n : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFirstSpace (n : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSecondGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSecondSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthMatrixDGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthMatrixDSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_directional_C3At {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 3 f) (v x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffAt ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x₀ := by
  obtain ⟨g, hg, hge, A, DA, hA, hDA⟩ := exists_moore_coefficient_jet hn hα hα1 u f hu
    (hf.of_le (by norm_num)) x₀ hPDE hPD
  have hw : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v
  have hd : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hf (by norm_num) v
  have hDg : HasLocalHolderBound α (fderiv ℝ g) x₀ := by
    let : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
      coefficientJetMatrixDGroup n
    let : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
      coefficientJetMatrixDSpace n
    refine ⟨1, by norm_num, ‖DA‖ + 1, by positivity, ?_⟩
    intro x _ y _
    rw [← hDA x, ← hDA y]
    have hb : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x - OAI.Analysis.Normed.Function.Holder.HolderMap.value DA y‖ ≤ ‖DA‖ * dist x y ^ α := by
      simpa only using! (@OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
        (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ)
        inferInstance (coefficientJetMatrixDGroup n) (coefficientJetMatrixDSpace n) α DA x y)
    apply hb.trans
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  have hHw : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x₀ :=
    moore_directional_hessian_holder hn hα hα1 u f hu (hf.of_le (by norm_num)) v x₀ hPDE hPD
  have hDd : HasLocalHolderBound α (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v)) x₀ :=
    localHolderBound_of_C1At (hd.fderiv_right (m := 1) (by norm_num)).contDiffAt hα.le hα1.le
  have hAP : ∀ᶠ x in 𝓝 x₀, (g x).PosDef := by
    filter_upwards [hge, hPD] with x hx hy
    rw [hx]
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_posDef _ hy
  have heq : (fun x => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) =ᶠ[𝓝 x₀] f := hPDE
  have hEq : ∀ᶠ x in 𝓝 x₀,
      OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator g (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f v x := by
    filter_upwards [hge, heq.eventuallyEq_nhds] with x hx hy
    change (∑ i, ∑ j, g x i j * _) = _
    rw [hx]
    change OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (fun x => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x = _
    rw [OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_linearization_at _ hw.contDiffAt]
    exact OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu v (hf.differentiable (by norm_num) x) hy
  exact indexed_linear_C3At finProdFinEquiv hn hα hα1 g (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) x₀ hg hw (hd.of_le (by norm_num)) hDg hHw hDd hAP hEq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_C4On_of_C3 {n : ℕ} (hn : 3 ≤ n * 4)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 3 f)
    {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hPDE : ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ x ∈ Ω, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffOn ℝ 4 u Ω := by
  change ContDiffOn ℝ ((3 : WithTop ℕ∞) + 1) u Ω
  apply contDiffOn_succ_of_fderiv_apply (hu.differentiable (by norm_num)).differentiableOn
    (by intro he; norm_num at he)
  intro v
  have hh : ContDiffOn ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) Ω := by
    intro x hx
    apply (moore_directional_C3At hn (α := 1 / 2) (by norm_num) (by norm_num)
      u f hu hf v x ?_ ?_).contDiffWithinAt
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hPDE y hy
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hPD y hy
  apply hh.congr
  intro x hx
  rw [fderivWithin_of_isOpen hΩ hx]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_C4At_of_C3At {n : ℕ} (hn : 3 ≤ n * 4)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hu : ContDiffAt ℝ 3 u x₀) (hf : ContDiffAt ℝ 3 f x₀)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffAt ℝ 4 u x₀ := by
  obtain ⟨g, hg, hgu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨d, hd, hdf⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hHg : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x = OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    filter_upwards [hgu.eventuallyEq_nhds] with x hx
    exact OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hx
  have hp : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) = d x ∧
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef := by
    filter_upwards [hHg, hdf, hPDE, hPD] with x hx hy hz hw
    rw [hx, hy]
    exact ⟨hz, hw⟩
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hp
  have hc := moore_C4On_of_C3 hn g d hg hd isOpen_ball
    (fun x hx => (hh hx).1) (fun x hx => (hh hx).2)
  exact ((hc x₀ (mem_ball_self hr)).contDiffAt (ball_mem_nhds x₀ hr)).congr_of_eventuallyEq hgu.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_C4On_of_C3On {n : ℕ} (hn : 3 ≤ n * 4)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 3 u Ω) (hf : ContDiffOn ℝ 3 f Ω)
    (hPDE : ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ x ∈ Ω, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffOn ℝ 4 u Ω := by
  intro x hx
  apply (moore_C4At_of_C3At hn u f x ((hu x hx).contDiffAt (hΩ.mem_nhds hx))
    ((hf x hx).contDiffAt (hΩ.mem_nhds hx)) ?_ ?_).contDiffWithinAt
  · filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hPDE y hy
  · filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hPD y hy

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1837

noncomputable section WrapFile1838
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthEquationFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthEquationFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthEquationSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthEquationSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem directional_sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (a : I → E → ℝ) (v x : E)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    directionalDerivative (fun y => ∑ i, a i y) v x =
      ∑ i, directionalDerivative (a i) v x := by
  unfold directionalDerivative
  have he : (fun y => ∑ i, a i y) = ∑ i, a i := by
    funext y
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [Finset.sum_apply, sum_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) (fderiv_sum (u := Finset.univ) (fun i _ => ha i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem directional_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → ℝ) (v x : E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    directionalDerivative (fun y => a y * b y) v x =
      a x * directionalDerivative b v x + directionalDerivative a v x * b x := by
  unfold directionalDerivative
  change (fderiv ℝ (a * b) x) v = _
  rw [fderiv_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedNondivergence_directional {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (v x : EuclideanSpace ℝ I) :
    directionalDerivative (indexedNondivergenceOperator A u) v x =
      indexedNondivergenceOperator A (directionalDerivative u v) x +
      indexedNondivergenceOperator
        (fun y i j => directionalDerivative (fun z => A z i j) v y) u x := by
  have hentry (i j : I) : ContDiff ℝ 1 (fun y => A y i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hA i)) j
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hh (i j : I) : ContDiff ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    (hH.clm_apply contDiff_const).clm_apply contDiff_const
  unfold indexedNondivergenceOperator
  rw [directional_sum _ v x (fun i =>
    (ContDiff.sum (fun j _ => (hentry i j).mul (hh i j))).differentiable one_ne_zero x)]
  simp_rw [directional_sum _ v x (fun j =>
    ((hentry _ j).mul (hh _ j)).differentiable one_ne_zero x)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_mul _ _ v x ((hentry i j).differentiable one_ne_zero x)
    ((hh i j).differentiable one_ne_zero x)]
  congr 1
  congr 1
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x v = _
  rw [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt,
    OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreSecondForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (v w : CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  directionalDerivative (directionalDerivative f v) w x -
    indexedNondivergenceOperator
      (fun y i j => directionalDerivative
        (fun z => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z) i j) w y)
      (directionalDerivative u v) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_second_directional_equation {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 2 f)
    (v w x : CoordinateSpace n 4)
    (hPDE : ∀ᶠ y in 𝓝 x, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) = f y) :
    indexedNondivergenceOperator
      (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (directionalDerivative (directionalDerivative u v) w) x =
        mooreSecondForcing u f v w x := by
  let A := fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num)))
  have hv : ContDiff ℝ 3 (directionalDerivative u v) :=
    contDiff_directionalDerivative hu (by norm_num) v
  have heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f := hPDE
  have hfirst : indexedNondivergenceOperator A (directionalDerivative u v)
      =ᶠ[𝓝 x] directionalDerivative f v := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    rw [mooreRealMatrix_linearization_at _ (hv.of_le (by norm_num)).contDiffAt]
    exact mooreLinearization_directional_eq (hu.of_le (by norm_num)) v
      (hf.differentiable (by norm_num) y) hy
  have hdiff := congrArg (fun L : CoordinateSpace n 4 →L[ℝ] ℝ => L w)
    (hfirst.fderiv_eq (𝕜 := ℝ))
  change directionalDerivative (indexedNondivergenceOperator A (directionalDerivative u v)) w x =
    directionalDerivative (directionalDerivative f v) w x at hdiff
  rw [indexedNondivergence_directional A (directionalDerivative u v) hA hv w x] at hdiff
  exact eq_sub_of_add_eq hdiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreSecondForcing {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (v w : CoordinateSpace n 4) : ContDiff ℝ 1 (mooreSecondForcing u f v w) := by
  have hA : ContDiff ℝ 2 (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) :=
    (contDiff_mooreRealMatrix n 2).comp (contDiff_quaternionHessian_two OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hv : ContDiff ℝ 3 (directionalDerivative u v) :=
    contDiff_directionalDerivative hu (by norm_num) v
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (directionalDerivative u v))) :=
    (hv.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hfv : ContDiff ℝ 2 (directionalDerivative f v) :=
    contDiff_directionalDerivative hf (by norm_num) v
  apply (contDiff_directionalDerivative hfv (by norm_num) w).sub
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_directionalDerivative
    (contDiff_pi.mp (contDiff_pi.mp hA i) j) (by norm_num) w).mul
      ((hH.clm_apply contDiff_const).clm_apply contDiff_const)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1838

noncomputable section WrapFile1839
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFieldFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFieldFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFieldSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthFieldSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedFieldCorrection (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j *
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ T x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ T x (EuclideanSpace.single i 1)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_field_correction (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x =
      indexedNondivergenceOperator A (directionalDerivative u (T x)) x +
        indexedFieldCorrection A u T x := by
  unfold indexedNondivergenceOperator indexedFieldCorrection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT, hessian_directionalDerivative hu]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedFieldCommutator (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  indexedFieldCorrection A u T x -
    indexedNondivergenceOperator (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) u x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_field_equation (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u f : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : EuclideanSpace ℝ I) (heq : indexedNondivergenceOperator A u =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x =
      OAI.Analysis.PDE.Elliptic.fieldDerivative f T x + indexedFieldCommutator A u T x := by
  have hd := congrArg (fun L : EuclideanSpace ℝ I →L[ℝ] ℝ => L (T x))
    (heq.fderiv_eq (𝕜 := ℝ))
  change directionalDerivative (indexedNondivergenceOperator A u) (T x) x = _ at hd
  rw [indexedNondivergence_directional A u hA hu] at hd
  have hc := indexed_field_correction A u T hu hT x
  have ht : indexedNondivergenceOperator
      (fun y i j => directionalDerivative (fun z => A z i j) (T x) y) u x =
      indexedNondivergenceOperator
        (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) u x := rfl
  rw [ht] at hd
  unfold indexedFieldCommutator
  change _ = OAI.Analysis.PDE.Elliptic.fieldDerivative f T x at hd
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_indexedFieldCorrection {k : WithTop ℕ∞}
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (hA : ContDiff ℝ k A)
    (hDu : ContDiff ℝ k (fderiv ℝ u)) (hHu : ContDiff ℝ k (fderiv ℝ (fderiv ℝ u)))
    (hDT : ContDiff ℝ k (fderiv ℝ T)) (hHT : ContDiff ℝ k (fderiv ℝ (fderiv ℝ T))) :
    ContDiff ℝ k (indexedFieldCorrection A u T) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    (((hHu.clm_apply contDiff_const).clm_apply (hDT.clm_apply contDiff_const)).add
      ((hHu.clm_apply contDiff_const).clm_apply (hDT.clm_apply contDiff_const)) |>.add
        (hDu.clm_apply ((hHT.clm_apply contDiff_const).clm_apply contDiff_const)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_indexedFieldCommutator
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (hA : ContDiff ℝ 2 A)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 3 T) :
    ContDiff ℝ 1 (indexedFieldCommutator A u T) := by
  have hDu : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hHu : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
  have hDT : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hHT : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hDT.fderiv_right (by norm_num)
  apply (contDiff_indexedFieldCorrection A u T (hA.of_le (by norm_num))
    (hDu.of_le (by norm_num)) hHu (hDT.of_le (by norm_num)) hHT).sub
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative (contDiff_pi.mp (contDiff_pi.mp hA i) j)
    (hT.of_le (by norm_num)) (by norm_num)).mul
      ((hHu.clm_apply contDiff_const).clm_apply contDiff_const)

end Indexed

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreFirstFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  OAI.Analysis.PDE.Elliptic.fieldDerivative f T x +
    indexedFieldCorrection (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_first_field_equation {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : CoordinateSpace n 4) (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x = mooreFirstFieldForcing u f T x := by
  rw [indexed_field_correction _ u T hu hT x]
  unfold mooreFirstFieldForcing
  congr 1
  rw [mooreRealMatrix_linearization_at _
    (contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)).contDiffAt]
  exact mooreLinearization_directional_eq hu (T x) hf heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreSecondFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  OAI.Analysis.PDE.Elliptic.fieldDerivative (mooreFirstFieldForcing u f T) S x +
    indexedFieldCommutator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_second_field_equation {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hf : ContDiff ℝ 1 f) (x : CoordinateSpace n 4)
    (heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S) x = mooreSecondFieldForcing u f T S x := by
  apply indexed_field_equation
    (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (OAI.Analysis.PDE.Elliptic.fieldDerivative u T)
    (mooreFirstFieldForcing u f T) S
    ((contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num))))
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hT (by norm_num)) hS x
  filter_upwards [heq.eventuallyEq_nhds] with y hy
  exact moore_first_field_equation u f T (hu.of_le (by norm_num))
    (hT.of_le (by norm_num)) y (hf.differentiable one_ne_zero y) hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreSecondFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (mooreSecondFieldForcing u f T S) := by
  have hA : ContDiff ℝ 2 (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) :=
    (contDiff_mooreRealMatrix n 2).comp (contDiff_quaternionHessian_two OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hDu : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hHu : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
  have hDT : ContDiff ℝ 3 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hHT : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ T)) := hDT.fderiv_right (by norm_num)
  have hfirst : ContDiff ℝ 2 (mooreFirstFieldForcing u f T) :=
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hf (hT.of_le (by norm_num)) (by norm_num)).add
      (contDiff_indexedFieldCorrection _ u T hA (hDu.of_le (by norm_num)) hHu
        (hDT.of_le (by norm_num)) hHT)
  exact (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hfirst (hS.of_le (by norm_num)) (by norm_num)).add
    (contDiff_indexedFieldCommutator _ (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S hA
      (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu (hT.of_le (by norm_num)) (by norm_num)) hS)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1839

noncomputable section WrapFile1841
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem hasFDerivAt_seven
    {V A B C D F G H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : V → A} {b : V → B} {c : V → C} {d : V → D}
    {f : V → F} {g : V → G} {h : V → H}
    {a' : V →L[ℝ] A} {b' : V →L[ℝ] B} {c' : V →L[ℝ] C} {d' : V →L[ℝ] D}
    {f' : V →L[ℝ] F} {g' : V →L[ℝ] G} {h' : V →L[ℝ] H} {x : V}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x)
    (hd : HasFDerivAt d d' x) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => (((a y, b y), (c y, d y)), ((f y, g y), h y)))
      (((a'.prod b').prod (c'.prod d')).prod ((f'.prod g').prod h')) x :=
  ((ha.prodMk hb).prodMk (hc.prodMk hd)).prodMk ((hf.prodMk hg).prodMk hh)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetCLMAdd (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    AddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetCLMModule (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetEuclideanAdd : AddCommGroup (EuclideanSpace ℝ I) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetEuclideanModule : Module ℝ (EuclideanSpace ℝ I) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVector1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVector1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVector2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVector2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVector3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVector3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalarFirstAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetScalarSecondAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVectorFirstAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetVectorSecondAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetLeftAdd :
    AddCommMonoid ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetRightAdd :
    AddCommMonoid ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetLeftGroup :
    NormedAddCommGroup ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetLeftSpace :
    NormedSpace ℝ ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetRightGroup :
    NormedAddCommGroup ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetRightSpace :
    NormedSpace ℝ ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev FirstFieldJet (I : Type*) [Fintype I] :=
  ((Matrix I I ℝ × (EuclideanSpace ℝ I →L[ℝ] ℝ)) ×
    ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) × EuclideanSpace ℝ I)) ×
    (((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)) ×
      (EuclideanSpace ℝ I →L[ℝ] ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetFullGroup : NormedAddCommGroup (FirstFieldJet I) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceJetFullSpace : NormedSpace ℝ (FirstFieldJet I) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def firstFieldExpression (z : FirstFieldJet I) : ℝ :=
  z.2.2 z.1.2.2 + ∑ i : I, ∑ j : I, z.1.1.1 i j *
    (z.1.2.1 (EuclideanSpace.single i 1) (z.2.1.1 (EuclideanSpace.single j 1)) +
      z.1.2.1 (EuclideanSpace.single j 1) (z.2.1.1 (EuclideanSpace.single i 1)) +
      z.1.1.2 (z.2.1.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_firstFieldExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (firstFieldExpression (I := I)) := by
  unfold firstFieldExpression
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def firstFieldJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ) (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) :
    FirstFieldJet I :=
  (((A x, fderiv ℝ u x), (fderiv ℝ (fderiv ℝ u) x, T x)),
    ((fderiv ℝ T x, fderiv ℝ (fderiv ℝ T) x), fderiv ℝ f x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem firstFieldExpression_jet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ)
    (u f : (EuclideanSpace ℝ I) → ℝ) (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) :
    firstFieldExpression (firstFieldJet A u f T x) =
      OAI.Analysis.PDE.Elliptic.fieldDerivative f T x + indexedFieldCorrection A u T x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def firstFieldJetDifferential (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) : (EuclideanSpace ℝ I) →L[ℝ] FirstFieldJet I :=
  (((fderiv ℝ A x).prod (fderiv ℝ (fderiv ℝ u) x)).prod
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).prod (fderiv ℝ T x))).prod
      (((fderiv ℝ (fderiv ℝ T) x).prod (fderiv ℝ (fderiv ℝ (fderiv ℝ T)) x)).prod
        (fderiv ℝ (fderiv ℝ f) x))

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_firstFieldJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    HasFDerivAt (firstFieldJet A u f T) (firstFieldJetDifferential A u f T x) x := by
  have hu1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hu2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu1.fderiv_right (by norm_num)
  have hT1 : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hT2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hT1.fderiv_right (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact hasFDerivAt_seven (hA.differentiable one_ne_zero x).hasFDerivAt
    (hu1.differentiable (by norm_num) x).hasFDerivAt
    (hu2.differentiable one_ne_zero x).hasFDerivAt
    (hT.differentiable (by norm_num) x).hasFDerivAt
    (hT1.differentiable (by norm_num) x).hasFDerivAt
    (hT2.differentiable one_ne_zero x).hasFDerivAt
    (hf1.differentiable one_ne_zero x).hasFDerivAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_field_source_derivative (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => OAI.Analysis.PDE.Elliptic.fieldDerivative f T y + indexedFieldCorrection A u T y) S x =
      fderiv ℝ firstFieldExpression (firstFieldJet A u f T x)
        (firstFieldJetDifferential A u f T x (S x)) := by
  have h := ((contDiff_firstFieldExpression (I := I) 1).differentiable one_ne_zero
    (firstFieldJet A u f T x)).hasFDerivAt.comp x
      (hasFDerivAt_firstFieldJet A u f T hA hu hf hT x)
  exact congrArg (fun L : (EuclideanSpace ℝ I) →L[ℝ] ℝ => L (S x)) h.fderiv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1841
