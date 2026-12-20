import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part078
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part079
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part080
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part081
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part082
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part083
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part084

noncomputable section WrapFile1602
noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_interior_third_physical_schauder (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) {Γ K O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΓK : Γ ⊆ K}
    (hO : IsOpen O) (hKO : K ⊆ O) {α ell Λ R ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hball : closedBall x₀ ρ ⊆ K) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ), ContDiff ℝ 4 u → DifferentiableOn ℝ f O →
      (∀ x ∈ O, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΓK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ell*‖z‖^2 ≤ inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x₀) z)) →
      (∀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x₀) z) ≤ Λ*‖z‖^2) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∀ B, 0 ≤ B → (∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*dist x y^α) →
      (∀ x ∈ closedBall x₀ δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+R)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+R))*‖x-y‖^α) := by
  have hball' : closedBall (e.symm x₀) ρ ⊆ e ⁻¹' K := by
    intro x hx
    apply hball
    have hd : dist (e x) x₀ = dist x (e.symm x₀) := by
      simpa only [e.apply_symm_apply] using e.isometry.dist_eq x (e.symm x₀)
    simpa only [mem_closedBall,hd] using hx
  obtain ⟨δ,hδ,hlocal⟩ := moore_interior_third_pointwise_schauder (hΓK := hΓK)
    hm e hO hKO hα hα1 hell hΛ hR hρ (e.symm x₀) hball'
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
  refine ⟨D,hD,?_⟩
  intro u f hu hf heq U hUn hU₁ hU₂ hlower hupper T hT B hB hfn hfh
  obtain ⟨T',hT'n,hT'⟩ := exists_third_holder_isometry e hα.le u hu T hT
  have hh := hestimate u f hu hf heq U hUn hU₁ hU₂
    (by simpa only [e.apply_symm_apply] using hlower)
    (by simpa only [e.apply_symm_apply] using hupper) T' hT' B hB hfn hfh
  have hbudget : ε*‖T'‖+D*(B+R) ≤ ε*‖T‖+D*(B+R) := add_le_add (mul_le_mul_of_nonneg_left hT'n hε.le) le_rfl
  have hin x (hx : x ∈ closedBall x₀ δ) : e.symm x ∈ closedBall (e.symm x₀) δ := by
    simpa only [mem_closedBall,e.symm.isometry.dist_eq] using hx
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  constructor
  · intro x hx
    have hx' := (hh.1 (e.symm x) (hin x hx)).trans hbudget
    simpa only [norm_third_isometry_comp e u hu3,e.apply_symm_apply] using hx'
  · intro x hx y hy
    have hxy := (hh.2 (e.symm x) (hin x hx) (e.symm y) (hin y hy)).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))
    have hd : ‖e.symm x-e.symm y‖ = ‖x-y‖ := by rw [← map_sub,e.symm.norm_map]
    simpa only [norm_third_sub_isometry_comp e u hu3,e.apply_symm_apply,hd] using hxy

end OAI.Analysis.PDE.Schauder
end
end WrapFile1602

noncomputable section WrapFile1604
noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance globalThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance globalThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance globalThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance globalThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance globalThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance globalThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_interior_third_global_jet_schauder (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) {Γ K O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΓK : Γ ⊆ K}
    (hO : IsOpen O) (hOK : O ⊆ K) {α ell Λ R ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hball : closedBall x₀ ρ ⊆ O) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ), ContDiff ℝ 4 u → DifferentiableOn ℝ f O →
      (∀ x ∈ O, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΓK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ell*‖z‖^2 ≤ inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x₀) z)) →
      (∀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x₀) z) ≤ Λ*‖z‖^2) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∀ B, 0 ≤ B → (∀ x ∈ O, ‖fderiv ℝ f x‖ ≤ B) →
      (∀ x ∈ O, ∀ y ∈ O, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*dist x y^α) →
      (∀ x ∈ closedBall x₀ δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+R)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+R))*‖x-y‖^α) := by
  let S := closedBall x₀ ρ
  have hSK : S ⊆ K := hball.trans hOK
  obtain ⟨δ,hδ,hlocal⟩ := moore_interior_third_physical_schauder
    (hΓK := empty_subset S) hm e hO hball hα hα1 hell hΛ hR hρ x₀ (Subset.refl S)
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
  refine ⟨D,hD,?_⟩
  intro u f hu hf heq U hUn hU₀ hU₁ hU₂ hlower hupper T hT B hB hfn hfh
  obtain ⟨U',hU'n,hU'₀,hU'₁,hU'₂⟩ := exists_actual_C2Holder_restriction hSK hα.le
    u (hu.of_le (by norm_num)) U hU₀ hU₁ hU₂
  obtain ⟨T',hT'n,hT'⟩ := exists_holder_restriction hSK hα.le T
  have hTactual (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value T' x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
    rw [hT',hT]
  have hh := hestimate u f hu hf heq U' (hU'n.trans hUn) hU'₁ hU'₂ hlower hupper
    T' hTactual B hB (fun x hx => hfn x (hball hx))
    (fun x hx y hy => hfh x (hball hx) y (hball hy))
  have hbudget : ε*‖T'‖+D*(B+R) ≤ ε*‖T‖+D*(B+R) := add_le_add (mul_le_mul_of_nonneg_left hT'n hε.le) le_rfl
  constructor
  · intro x hx
    exact (hh.1 x hx).trans hbudget
  · intro x hx y hy
    exact (hh.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1604

noncomputable section WrapFile1605
noncomputable section
open Set Metric Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.local_third_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx₀ : r x₀ < 0) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
      (∀ x ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ (ε*‖T‖+D)*‖x-y‖^d.exponent) := by
  have hO : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  have hcball : closedBall x₀ (ρ/2) ⊆ {x | r x < 0} :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hball
  obtain ⟨δ,hδ,hlocal⟩ := moore_interior_third_global_jet_schauder (hΓK := hΩK)
    hn (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm hO hΩK d.exponent_pos d.exponent_lt_one d.lower_pos
    d.upper_nonneg d.normBound_pos.le (half_pos hρ) x₀ hcball
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D₀,hD₀,hestimate⟩ := hlocal ε hε
  let D := D₀*(d.densityBound+d.normBound)+1
  have hD : 0 < D := by
    dsimp only [D]
    have hb := d.densityBound_nonneg
    have hR := d.normBound_pos
    positivity
  refine ⟨D,hD,?_⟩
  intro s T hT
  have hh := hestimate (fun y => B₀ y+s.u y) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t)
    (hB₀.add s.smooth) ((OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num)).differentiableOn
    s.equation (d.jets s) (d.jet_norm s) (d.jet_value s) (d.jet_first s) (d.jet_second s)
    (fun v => (d.coefficient_bounds s x₀ hx₀ v).1)
    (fun v => (d.coefficient_bounds s x₀ hx₀ v).2) T hT d.densityBound d.densityBound_nonneg
    (fun x hx => d.density_norm s.t s.parameter x hx.le)
    (fun x hx y hy => d.density_holder s.t s.parameter x hx.le y hy.le)
  have hbudget : ε*‖T‖+D₀*(d.densityBound+d.normBound) ≤ ε*‖T‖+D := by
    dsimp only [D]
    linarith
  constructor
  · intro x hx
    exact (hh.1 x hx).trans hbudget
  · intro x hx y hy
    exact (hh.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1605

noncomputable section WrapFile1611
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathGlobalThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathGlobalThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathGlobalThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathGlobalThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathGlobalThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathGlobalThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def BoundaryThirdPathEstimate
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), r x₀ = 0 → ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
    ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
    ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent,
    (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 → ∀ y ∈ closedBall x₀ δ, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
          (ε*‖T‖+D)*dist x y^d.exponent)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.closed_local_third_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hb : BoundaryThirdPathEstimate d) (x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx₀ : r x₀ ≤ 0) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
      (∀ x ∈ closedBall x₀ δ, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall x₀ δ, r x ≤ 0 → ∀ y ∈ closedBall x₀ δ, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            (ε*‖T‖+D)*dist x y^d.exponent) := by
  rcases lt_or_eq_of_le hx₀ with hxi | hxb
  · obtain ⟨δ,hδ,hlocal⟩ := d.local_third_estimate e lat hn hr hB₀ hF₀ hF₁ x₀ hxi
    refine ⟨δ,hδ,?_⟩
    intro ε hε
    obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
    refine ⟨D,hD,?_⟩
    intro s T hT
    obtain ⟨hval,hholder⟩ := hestimate s T hT
    exact ⟨fun x hx _ => hval x hx, fun x hx _ y hy _ => by
      simpa only [dist_eq_norm] using hholder x hx y hy⟩
  · exact hb x₀ hxb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_third_norm_of_boundary
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : BoundaryThirdPathEstimate d)
    (T : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent)
    (hT : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (T s) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) :
    ∃ M > 0, ∀ s, ‖T s‖ ≤ M := by
  let g (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)))
  have hgp (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (g s) :=
    (hBp.add s.periodic).fderiv.fderiv.fderiv
  obtain ⟨M,hM,hbound⟩ := OAI.Analysis.PDE.Dirichlet.lattice_holder_norm_absorption_of_pointwise
    e lat hK hr hrp hbounded d.exponent_pos g hgp T hT
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by
      intro x₀
      have hclosed : r x₀ ≤ 0 := x₀.property.2
      obtain ⟨δ,hδ,hlocal⟩ := d.closed_local_third_estimate
        e lat hn hr hB₀ hF₀ hF₁ hb x₀ hclosed
      refine ⟨δ,hδ,?_⟩
      intro ε hε
      obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
      refine ⟨D,hD,?_⟩
      intro s y hy
      have hyb : (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) ∈ closedBall (x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) δ := hy
      obtain ⟨hval,hholder⟩ := hestimate s (T s) (hT s)
      constructor
      · rw [mul_one]
        exact hval y hyb y.property.2
      · intro z hz
        have hzb : (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) ∈ closedBall (x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) δ := hz
        rw [mul_one]
        exact hholder y hyb y.property.2 z hzb z.property.2)
  exact ⟨M,hM,fun s => by simpa only [mul_one] using hbound s⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_third_holder_of_boundary
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : BoundaryThirdPathEstimate d) :
    ∃ M > 0, ∃ T : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent,
      ∀ s, ‖T s‖ ≤ M ∧ ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T s) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x := by
  classical
  have hex (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    OAI.Analysis.PDE.Dirichlet.exists_periodic_third_derivative_field e lat hK hr hrp hbounded
      (fun y => B₀ y+s.u y) (hB₀.add s.smooth) (hBp.add s.periodic)
      d.exponent_pos.le d.exponent_lt_one.le
  choose T hT using hex
  obtain ⟨M,hM,hbound⟩ := d.uniform_third_norm_of_boundary
    e lat hK hn hr hB₀ hF₀ hF₁ hrp hBp hbounded hb T hT
  exact ⟨M,hM,T,fun s => ⟨hbound s,hT s⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_third_bounds_of_boundary
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : BoundaryThirdPathEstimate d) :
    ∃ M > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            M*dist x y^d.exponent) := by
  obtain ⟨M,hM,T,hT⟩ := d.uniform_third_holder_of_boundary
    e lat hK hn hr hB₀ hF₀ hF₁ hrp hBp hbounded hb
  refine ⟨M,hM,?_⟩
  intro s
  constructor
  · intro x hx
    simpa only [(hT s).2] using (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (T s) ⟨x,hx⟩).trans (hT s).1
  · intro x hx y hy
    have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (T s) ⟨x,hx⟩ ⟨y,hy⟩
    rw [(hT s).2, (hT s).2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hT s).1 (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1611

noncomputable section WrapFile1628
open Set Module Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathRegThirdFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathRegThirdFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathRegThirdSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathRegThirdSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathRegThirdThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathRegThirdThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.contDiffOn_three_closed_of_boundary
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hb : OAI.Analysis.PDE.Schauder.BoundaryThirdPathEstimate d)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t) :
    ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨M,hM,hbound⟩ := d.uniform_third_bounds_of_boundary
    e lat hK (by omega) hr.continuous hB₀ hF₀ hF₁ hrp hBp hbounded hb
  have h₀ (j : ℕ) (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) :
      ‖B₀ x+(s j).u x‖ ≤ d.normBound := by
    rw [← d.jet_value (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets (s j))).norm_coe_le_norm ⟨x,hx⟩).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le (d.jets (s j))).trans (d.jet_norm (s j)))
  have h₁ (j : ℕ) (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) :
      ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ d.normBound := by
    rw [← d.jet_first (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (d.jets (s j))).norm_coe_le_norm ⟨x,hx⟩).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le (d.jets (s j))).trans (d.jet_norm (s j)))
  have h₂ (j : ℕ) (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) :
      ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ d.normBound := by
    rw [← d.jet_second (s j) ⟨x,hx⟩]
    have hnorm : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (d.jets (s j)) ⟨x,hx⟩‖ ≤ ‖d.jets (s j)‖ :=
      (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (d.jets (s j)).val.2.2 ⟨x,hx⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    exact hnorm.trans (d.jet_norm (s j))
  have hu (j : ℕ) : ContDiff ℝ 3 (fun x => B₀ x+(s (L.subsequence j)).u x) :=
    (hB₀.add ((s (L.subsequence j)).smooth)).of_le (by norm_num)
  have hv (x : (CoordinateSpace n 4)) (hx : r x < 0) :
      Tendsto (fun j => B₀ x+(s (L.subsequence j)).u x) atTop
        (𝓝 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) x)) := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) (x := x) hx.le]
    exact L.converges ⟨x,hx.le⟩
  obtain ⟨hC₃,T,_,hT⟩ := exists_closed_third_derivative_of_uniform_bound
    hr hreg _ hu _ hv d.exponent_pos d.normBound_pos.le d.normBound_pos.le hM.le
    (fun j => h₀ (L.subsequence j)) (fun j => h₁ (L.subsequence j))
    (fun j => h₂ (L.subsequence j)) (fun j => (hbound (s (L.subsequence j))).1)
    (fun j => (hbound (s (L.subsequence j))).2)
  exact OAI.Analysis.PDE.Dirichlet.C2Holder.contDiffOn_three_closed_of_trace hr hreg L.value hC₃ (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) hT

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1628

noncomputable section WrapFile1529
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance remainderJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance remainderJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance remainderJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance remainderJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_remainder_difference_le {F : Type*} [SeminormedAddCommGroup F] (a b c d : F) :
    ‖(a-b)-(c-d)‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [show (a-b)-(c-d) = (a-c)-(b-d) by abel]
  exact norm_sub_le _ _

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem c2JetHolderBoundsOn_sub {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {S : Set E} {α A B : ℝ} (hfb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α A)
    (hgb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn g S α B) :
    OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun x => f x-g x) S α (A+B) := by
  have hd x : fderiv ℝ (fun y => f y-g y) x = fderiv ℝ f x-fderiv ℝ g x :=
    fderiv_sub (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _)
  have hd₂ x := second_fderiv_sub_fun f g hf hg x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (norm_sub_le _ _).trans (add_le_add (hfb.value x hx) (hgb.value x hx))
  · intro x hx
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.first x hx) (hgb.first x hx))
  · intro x hx
    rw [hd₂]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.second x hx) (hgb.second x hx))
  · intro x hx y hy
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.value_sub x hx y hy) (hgb.value_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd,hd]
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.first_sub x hx y hy) (hgb.first_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd₂,hd₂]
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.second_sub x hx y hy) (hgb.second_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem c2JetHolderBoundsOn_mono {f : E → ℝ} {S : Set E} {α A B : ℝ}
    (h : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α A) (hAB : A ≤ B) : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α B := by
  refine ⟨fun x hx => (h.value x hx).trans hAB,
    fun x hx => (h.first x hx).trans hAB, fun x hx => (h.second x hx).trans hAB,?_,?_,?_⟩
  · intro x hx y hy
    exact (h.value_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.first_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.second_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_remainder_jet_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn ((fun x => u x-B₀ x) ∘ G) S α V := by
  obtain ⟨C,hC,hjet⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := OAI.Analysis.PDE.Dirichlet.exists_smooth_jet_holder_bounds (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2
  apply c2JetHolderBoundsOn_mono (c2JetHolderBoundsOn_sub
    (hu.comp (hG.of_le (by norm_num))) ((hB₀.comp hG).of_le (by norm_num))
    (hjet u hu U hU0 hU1 hU2) hbackground)
  exact add_le_add (mul_le_mul_of_nonneg_left hUn hC.le) le_rfl

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1529

noncomputable section WrapFile1393
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance subChartFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance subChartFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance subChartSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance subChartSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance subChartThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance subChartThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_subtracted_chart_third_holder
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 3 u →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) x) ∧
        ‖P‖ ≤ C*(1+‖U‖+‖T‖) := by
  obtain ⟨C₀, hC₀, hchart⟩ := exists_uniform_chart_third_holder hΩK hS hSc
    hcompact hdiam hG hGK hGΩ hα hα1
  have hb : ContDiff ℝ 4 (fun y => B₀ (G y)) := hB₀.comp hG
  obtain ⟨Q, hQ⟩ := exists_fixed_third_holder hcompact _ hb hα hα1
  refine ⟨C₀+‖Q‖+1, by positivity, ?_⟩
  intro U u hu hU₁ hU₂ T hT
  obtain ⟨P, hP, hPn⟩ := hchart U u hu hU₁ hU₂ T hT
  obtain ⟨V, hv, hn⟩ := exists_subtracted_third_holder
    (hu.comp (hG.of_le (by norm_num))) (hb.of_le (by norm_num)) P Q hP hQ
  exact ⟨V, hv, hn.trans (third_background_bound hC₀.le
    (norm_nonneg Q) (norm_nonneg U) (norm_nonneg T) hPn)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1393

noncomputable section WrapFile1877
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I A : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathLowerAssembly1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathLowerAssembly1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathLowerAssembly2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathLowerAssembly2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathLowerAssembly3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathLowerAssembly3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_subtracted_chart_jets_of_fields
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (B : (EuclideanSpace ℝ I) → ℝ) (hB : ContDiff ℝ 4 B)
    {α R₂ R₃ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (u : A → (EuclideanSpace ℝ I) → ℝ) (hu : ∀ a, ContDiff ℝ 3 (u a))
    (U : A → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hUn : ∀ a, ‖U a‖ ≤ R₂)
    (hU₀ : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.C2Holder.value (U a) x = u a x)
    (hU₁ : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U a) x = fderiv ℝ (u a) x)
    (hU₂ : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U a) x = fderiv ℝ (fderiv ℝ (u a)) x)
    (T : A → OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hTn : ∀ a, ‖T a‖ ≤ R₃)
    (hT : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (T a) x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u a))) x) :
    ∃ N > 0, ∀ a,
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u a (G z)-B (G z)) (closure S) α N ∧
      ∃ D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => u a (G z)-B (G z)))) x) ∧ ‖D‖ ≤ N := by
  obtain ⟨V,hV,hlower⟩ := exists_chart_remainder_jet_bound G
    (hG.of_le (by norm_num)) B (hB.of_le (by norm_num)) hcompact hSc.closure hGK
    (hΩK := hΩK) hα hα1 hR₂
  obtain ⟨C,hC,hchart⟩ := exists_uniform_subtracted_chart_third_holder hΩK hS hSc
    hcompact hdiam hG hGK hGΩ B hB hα hα1
  let N := V+C*(1+R₂+R₃)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hVN : V ≤ N := by
    have ht : 0 ≤ C*(1+R₂+R₃) := by positivity
    dsimp [N]; linarith
  have hCN : C*(1+R₂+R₃) ≤ N := by dsimp [N]; linarith
  refine ⟨N,hN,?_⟩
  intro a
  have hlo := hlower (u a) ((hu a).of_le (by norm_num)) (U a) (hUn a)
    (hU₀ a) (hU₁ a) (hU₂ a)
  refine ⟨c2JetHolderBoundsOn_mono hlo hVN,?_⟩
  obtain ⟨D,hD,hDn⟩ := hchart (U a) (u a) (hu a) (hU₁ a) (hU₂ a) (T a) (hT a)
  refine ⟨D,hD,hDn.trans (le_trans ?_ hCN)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hUn a)) (hTn a)) hC.le

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1877

noncomputable section WrapFile1584
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryPathEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure BoundaryThirdPathData
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) where
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  gradientBound : ℝ
  gradientBound_pos : 0 < gradientBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  coefficients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) d.exponent
  gradients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent
  coefficient_norm : ∀ s, ‖coefficients s‖ ≤ coefficientBound
  gradient_norm : ∀ s, ‖gradients s‖ ≤ gradientBound
  coefficient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficients s) x =
    OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
  gradient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (gradients s) x =
    (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t) x
  ellipticity : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)), r x ≤ 0 → ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_boundaryThirdPathData
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    Nonempty (BoundaryThirdPathData d) := by
  obtain ⟨a,b,_,ha,hb,_,hden⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e lat hK hr.continuous
    hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨N,hN,hcoefficient⟩ := OAI.Analysis.PDE.Elliptic.exists_actual_log_coefficient_bound (hΩK := hΩK)
    d.exponent_pos.le d.normBound_pos.le ha
  have hd (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx : r x ≤ 0) :
      a ≤ OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) ∧
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) ≤ b := by
    rw [path_equation_on_closed_sublevel hr hreg hB₀ hF₀ hF₁ s x hx]
    exact ⟨(hden s.t s.parameter x hx).1,(hden s.t s.parameter x hx).2.1⟩
  have haField (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    hcoefficient (fun y => B₀ y+s.u y) (d.jets s) (d.jet_norm s) (d.jet_second s)
      (fun x hx => (hd s x hx).1)
  choose A hAn hA using haField
  obtain ⟨Z,hZ,hgradient⟩ := densityPath_uniform_log_gradient_holder e lat hK hr.continuous
    hrper hbounded hne F₀ F₁ hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁ d.exponent_pos.le d.exponent_lt_one.le
  have hwField (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) := hgradient s.t s.parameter
  choose W hWn hW using hwField
  refine ⟨{
    coefficientBound := N
    coefficientBound_nonneg := hN
    gradientBound := Z
    gradientBound_pos := hZ
    lower := d.lower/b
    lower_pos := div_pos d.lower_pos hb
    upper := d.upper/a
    upper_nonneg := div_nonneg d.upper_nonneg ha.le
    coefficients := A
    gradients := W
    coefficient_norm := hAn
    gradient_norm := hWn
    coefficient_value := hA
    gradient_value := hW
    ellipticity := ?_ }⟩
  intro s x hx v
  exact log_bounds_of_determinant_bounds _ ha hb d.lower_pos.le d.upper_nonneg
    (hd s x hx) (d.closed_coefficient_bounds hr hreg hB₀ s x hx) v

end OAI.Analysis.PDE.Schauder
end
end WrapFile1584

noncomputable section WrapFile1585
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathSolutionFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathSolutionFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathSolutionSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathSolutionSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def BoundaryThirdPathData.toBoundaryLogSolution
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hGΩ : MapsTo G S {x | r x < 0})
    (hboundary : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1/2),
      x k = 0 → r (G (e₀ x)) = 0)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.PDE.Elliptic.BoundaryLogSolution e₀ k hΩK S G B₀ d.exponent d.normBound
      b.coefficientBound b.gradientBound b.lower b.upper where
  u := fun y => B₀ y+s.u y
  f := OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t
  U := d.jets s
  A := b.coefficients s
  W := b.gradients s
  smooth := hB₀.add s.smooth
  norm_U := d.jet_norm s
  norm_A := b.coefficient_norm s
  norm_W := b.gradient_norm s
  value_U := d.jet_value s
  first_U := d.jet_first s
  second_U := d.jet_second s
  value_A := b.coefficient_value s
  value_W := b.gradient_value s
  source_differentiable := fun x _ => (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num) (G x)
  equation := by
    intro x hx
    filter_upwards [(isOpen_lt hr (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
      (show _ ∈ {z | r z < 0} from hGΩ hx)] with y hy
    exact s.equation y hy
  lower := fun x hx v => (b.ellipticity s x hx v).1
  upper := fun x hx v => (b.ellipticity s x hx v).2
  trace := by
    intro x hx hxk
    rw [s.zero _ (hboundary x hx hxk),add_zero]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1585

noncomputable section WrapFile1677
open Set Metric InnerProductSpace Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_chart_schauder (hm : 3 ≤ m) (k : Fin m)
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ K}
    (himage : MapsTo G (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) K)
    (hinv : ∀ z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2),
      (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {C ell Λ N α : ℝ} (hC : 0 < C)
    (hDG : ‖fderiv ℝ G 0‖ ≤ C) (hDP : ‖fderiv ℝ P (G 0)‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ * ‖v‖^2) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N * dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2), z k = 0 → u (G z) = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
      (∀ x ∈ K, |F x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |F x-F y| ≤ B * dist x y^α) →
      (∀ x ∈ K, |u x| ≤ M) →
      (∀ x ∈ K, OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      SchauderJetBoundsOn (fun z => u (G z)) (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 δ)
        α (ε*‖U‖+D*(B+M)) := by
  let S := OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2)
  have hS0 : (0 : (EuclideanSpace ℝ (Fin m))) ∈ S := ⟨mem_closedBall_self (by norm_num), by simp⟩
  have hSc := OAI.Analysis.PDE.Elliptic.isCompact_closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2)
  have hSv := OAI.Analysis.PDE.Elliptic.convex_closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2)
  obtain ⟨CA, hCA, hfields⟩ := OAI.Analysis.PDE.Schauder.exists_chart_matrix_holder_fields G P hG
    (hP.of_le (by norm_num)) ⟨0, hS0⟩ hSc hSv (coordinate_half_patch_diameter k) hα.le hα1.le
  obtain ⟨CF, hCF, hforcing⟩ := exists_chart_raw_forcing_extension G
    (hG.of_le (by norm_num)) ⟨0, hS0⟩ hSc hSv hα
  let ell' := ell / C^2
  let Λ' := Λ * C^2
  have hell' : 0 < ell' := div_pos hell (sq_pos_of_pos hC)
  have hΛ' : 0 ≤ Λ' := mul_nonneg hΛ (sq_nonneg C)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell' hΛ'
      (mul_nonneg hCA.le hN) (mul_nonneg hCA.le hN) (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r * Real.sqrt Λ' < (1/2 : ℝ)/2 := by
    have hlt : r * (Real.sqrt Λ' + 1) < (1/8 : ℝ) :=
      (lt_div_iff₀ (by positivity)).mp hrnear
    nlinarith
  have himage' : MapsTo G ({x : (EuclideanSpace ℝ (Fin m)) | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact himage ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := exists_uniform_halfspace_equiv_chart_hessian_bound
    k G hG (by norm_num : (0 : ℝ) < 1/2) hr (Real.sqrt_nonneg Λ') hrK
      himage' (hΩK := hΩK) hα.le hα1.le
  have hnear (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ ball 0 (1/8)) (hzk : 0 ≤ z k) : z ∈ S := by
    exact ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hz), hzk⟩
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  let D := D₀*(CF+1)+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hz F B M hB hM hFn hFh hun heq U hU0 hU1 hU2
  obtain ⟨A', b, hA'n, hbn, hA', hb⟩ := hfields A hA N hN
    (fun z hz => hAn (G z) (himage hz)) (by
      intro x hx y hy
      simpa only [dist_eq_norm] using hAh (G x) (himage hx) (G y) (himage hy))
  obtain ⟨F', hF', hF'n⟩ := hforcing K himage B hB F hFn hFh
  have h0K : G 0 ∈ K := himage hS0
  have hji := (OAI.Analysis.PDE.Elliptic.chart_jacobians_inverse
    (hP.differentiable (by norm_num) (G 0)) (hG.differentiable (by norm_num) 0) (hinv 0 hS0)).1
  have helliptic := chart_matrix_ellipticity (fderiv ℝ P (G 0)) (fderiv ℝ G 0) (A (G 0))
    hji (hAs _ h0K) hC hDP hDG hell hΛ (hAl _ h0K) (hAu _ h0K)
  rw [← hA' 0 hS0] at helliptic
  obtain ⟨L, hLplane, hL, hLi, hLestimate⟩ := hestimate A' hA'n 0 (by simp)
    helliptic.1 helliptic.2.1 helliptic.2.2
  have hcut := (hcutoff L hL hLplane u (hu.of_le (by norm_num)) U hU0 hU1 hU2).2
  have hw : ContDiff ℝ 3 (fun z => u (G z)) := hu.comp hG
  have hflat := hLestimate b hbn (fun z => u (G z)) hw
    (fun z hzn hzk => hz z (hnear z hzn hzk.ge) hzk) F' (CH*‖U‖) M
    (mul_nonneg hCH.le (norm_nonneg U)) hM
    (fun z hzn hzk => hun (G z) (himage (hnear z hzn hzk))) (by
      intro z hzn hzk
      have hzs := hnear z hzn hzk
      rw [OAI.Analysis.PDE.Schauder.chart_nondivergence_equation A G P u (hG.of_le (by norm_num))
        (hP.of_le (by norm_num)) (hu.of_le (by norm_num)) A' b z
        (hAs _ (himage hzs)) (hinv z hzs) (hA' z hzs) (hb z hzs),
        hF' z hzs, heq _ (himage hzs)]) (by simpa only [zero_add] using hcut)
  have hsmall : ε/(CH+1) * (CH*‖U‖) ≤ ε*‖U‖ := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ = (CH/(CH+1))*(ε*‖U‖) := by ring
      _ ≤ 1*(ε*‖U‖) := mul_le_mul_of_nonneg_right hc (mul_nonneg hε.le (norm_nonneg U))
      _ = _ := one_mul _
  have hforce : D₀*(‖F'‖+M) ≤ D*(B+M) := by
    have hbase : ‖F'‖+M ≤ (CF+1)*(B+M) := by nlinarith
    have hDbase : D₀*(CF+1) ≤ D := by dsimp only [D]; linarith
    exact (mul_le_mul_of_nonneg_left hbase hD₀.le).trans
      ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDbase (add_nonneg hB hM)))
  have htotal : ε/(CH+1)*(CH*‖U‖)+D₀*(‖F'‖+M) ≤ ε*‖U‖+D*(B+M) := add_le_add hsmall hforce
  have hvalue : M ≤ ε*‖U‖+D*(B+M) := by
    have hD1 : 1 ≤ D := by
      have hp : 0 ≤ D₀*(CF+1) := mul_nonneg hD₀.le (by positivity)
      dsimp only [D]
      linarith
    nlinarith [mul_nonneg hε.le (norm_nonneg U)]
  have hδnear (z : (EuclideanSpace ℝ (Fin m))) (hzn : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (δ/2)) : z ∈ ball 0 δ :=
    (closedBall_subset_ball (by linarith)) hzn.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).1).trans hvalue
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).2.1).trans htotal
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).2.2).trans htotal
  · intro x hx y hy
    exact (hflat.2 x (hδnear x hx) hx.2 y (hδnear y hy) hy.2).trans
      (mul_le_mul_of_nonneg_right htotal (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1677

noncomputable section WrapFile1680
open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_pointwise_schauder (hm : 3 ≤ m) (k : Fin m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (a : (EuclideanSpace ℝ (Fin m)))
    (hra : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {ell Λ N α : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ * ‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N * dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B * dist x y^α) →
      (∀ x, r x ≤ 0 → |u x| ≤ M) →
      (∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      SchauderJetBoundsOn u (closedBall a δ ∩ {x | r x ≤ 0})
        α (ε*‖U‖+D*(B+M)) := by
  obtain ⟨c, C, G, P, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_coordinate_chart k hr a hreg isOpen_univ (mem_univ a)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have h0 : (0 : (EuclideanSpace ℝ (Fin m))) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  have hsmall (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) :
      z ∈ closedBall 0 2 := (closedBall_subset_closedBall (by norm_num)) hz.1
  have hlevel (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ closedBall 0 2) : r (G z) = -c*z k := by
    simpa only [hra, sub_zero] using (hchart z hz).2.2.1
  have himage : MapsTo G (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) {x | r x ≤ 0} := by
    intro z hz
    change r (G z) ≤ 0
    rw [hlevel z (hsmall z hz)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hz.2
  obtain ⟨δ₀, hδ₀, hlocal⟩ := boundary_chart_schauder hm k G P hG hP
    (hΩK := hΩD) himage (fun z hz => (hchart z (hsmall z hz)).2.1)
    hCpos (hchart 0 h0).2.2.2.1 (hchart 0 h0).2.2.2.2.2.2
    hell hΛ hN hα hα1
  obtain ⟨_, δ, hδ, V, hV, _, hδV, hGP, _, hPS⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_coordinate_chart_coverage k hc hP hG hG0 (hchart 0 h0).2.1
      (fun z hz => (hchart z hz).2.2.1) hra hδ₀
  have hPSc : MapsTo P (closedBall a δ ∩ {x | r x ≤ 0})
      (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 δ₀) := by
    intro x hx
    exact ⟨ball_subset_closedBall (hPS hx).1, (hPS hx).2⟩
  obtain ⟨CR, hCR, hreturn⟩ := exists_closedBall_chart_schauder_return_bound G P hG hP a δ
    (OAI.Analysis.PDE.Elliptic.convex_closedCoordinateHalfPatch k 0 δ₀) hPSc hV (fun x hx => hδV hx.1) hGP hα.le hα1.le
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D, hD, hestimate⟩ := hlocal (ε/(CR+1)) (div_pos hε (by positivity))
  refine ⟨CR*D, mul_pos hCR hD, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hu0 F B M hB hM hFn hFh hun heq U hU0 hU1 hU2
  have hzero (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) (hzk : z k = 0) :
      u (G z) = 0 := by
    apply hu0
    rw [hlevel z (hsmall z hz), hzk, mul_zero]
  have hb := hestimate A hA hAs hAl hAu hAn hAh u hu hzero F B M hB hM
    hFn hFh hun heq U hU0 hU1 hU2
  have hbound : 0 ≤ ε/(CR+1)*‖U‖+D*(B+M) := by positivity
  obtain ⟨h0, h1, h2, hH⟩ := hreturn u (hu.of_le (by norm_num)) _ hbound
    hb.value hb.first hb.second hb.second_holder
  have hback : SchauderJetBoundsOn u (closedBall a δ ∩ {x | r x ≤ 0}) α
      (CR*(ε/(CR+1)*‖U‖+D*(B+M))) := ⟨h0, h1, h2, hH⟩
  apply hback.mono_bound
  have hcsmall : CR/(CR+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hsmall' := mul_le_mul_of_nonneg_right hcsmall (mul_nonneg hε.le (norm_nonneg U))
  calc
    _ = (CR/(CR+1))*(ε*‖U‖)+(CR*D)*(B+M) := by ring
    _ ≤ ε*‖U‖+(CR*D)*(B+M) := add_le_add (by simpa only [one_mul] using hsmall') le_rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1680

noncomputable section WrapFile1681
open Set Metric Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {P V ι I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicFamilyFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicFamilyFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicFamilySecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicFamilySecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_schauder_family (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (A : I → (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (hA : ∀ i, Continuous (A i))
    (hAs : ∀ i x, r x ≤ 0 → (A i x).toLinearMap.IsSymmetric)
    (hAl : ∀ i x, r x ≤ 0 → ∀ z, ell*‖z‖^2 ≤ inner ℝ z (A i x z))
    (hAu : ∀ i x, r x ≤ 0 → ∀ z, inner ℝ z (A i x z) ≤ Λ*‖z‖^2)
    (hAn : ∀ i x, r x ≤ 0 → ‖A i x‖ ≤ N)
    (hAh : ∀ i x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖A i x-A i y‖ ≤ N*dist x y^α)
    (u : I → (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ∀ i, ContDiff ℝ 3 (u i))
    (hup : ∀ i, LatticePeriodic e b (u i))
    (hu0 : ∀ i x, r x = 0 → u i x = 0)
    (F : I → (EuclideanSpace ℝ (Fin m)) → ℝ) (B M : I → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hFn : ∀ i x, r x ≤ 0 → |F i x| ≤ B i)
    (hFh : ∀ i x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      |F i x-F i y| ≤ B i*dist x y^α)
    (hun : ∀ i x, r x ≤ 0 → |u i x| ≤ M i)
    (heq : ∀ i x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace (A i) (u i) x = F i x)
    (U : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU0 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (U i) x = u i x)
    (hU1 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U i) x = fderiv ℝ (u i) x)
    (hU2 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U i) x = fderiv ℝ (fderiv ℝ (u i)) x) :
    ∃ C > 0, ∀ i, ‖U i‖ ≤ C*(B i+M i) := by
  apply lattice_C2Holder_norm_absorption_of_pointwise e b hK hr.continuous hrp hbounded hα
    u hup U hU0 hU1 hU2 (fun i => B i+M i) (fun i => add_nonneg (hB i) (hM i))
  intro x
  have hx : r (x : (EuclideanSpace ℝ (Fin m))) ≤ 0 := x.property.2
  rcases lt_or_eq_of_le hx with hxi | hxb
  · have hopen : IsOpen {z : (EuclideanSpace ℝ (Fin m)) | r z < 0} := isOpen_lt hr.continuous continuous_const
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp hopen x hxi
    have hρclosed : closedBall (x : (EuclideanSpace ℝ (Fin m))) (ρ/2) ⊆ {z : (EuclideanSpace ℝ (Fin m)) | r z ≤ 0} := by
      intro z hz
      have hzb : z ∈ ball (x : (EuclideanSpace ℝ (Fin m))) ρ := lt_of_le_of_lt hz (half_lt_self hρ)
      have hzneg : r z < 0 := hρball hzb
      exact hzneg.le
    obtain ⟨δ, hδ, hlocal⟩ := interior_pointwise_schauder (hΩK := hΩD)
      hm hα hα1 hell hΛ hN (half_pos hρ) x hρclosed
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hestimate⟩ := hlocal ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    obtain ⟨hjets, hholder⟩ := hestimate (A i) (hAs i) (hAn i)
      (by simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hAh i) (hAl i x hx) (hAu i x hx)
      (u i) (hu i) (F i) (U i) (hU0 i) (hU1 i) (hU2 i) (B i) (M i) (hB i) (hM i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hun i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hFn i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, dist_eq_norm] using hFh i) (heq i)
    have hyball : (y : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ := hy
    obtain ⟨h0, h1, h2⟩ := hjets y hyball
    refine ⟨h0, h1, h2, ?_⟩
    intro z hz
    have hzball : (z : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ := hz
    simpa only [Subtype.dist_eq, dist_eq_norm] using hholder y hyball z hzball
  · let k : Fin m := ⟨0, by omega⟩
    obtain ⟨δ, hδ, hlocal⟩ := boundary_pointwise_schauder (hΩD := hΩD)
      hm k r hr x hxb (hreg x hxb) hell hΛ hN hα hα1
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hestimate⟩ := hlocal ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    have hjet := hestimate (A i) (hA i) (hAs i) (hAl i) (hAu i) (hAn i) (hAh i)
      (u i) (hu i) (hu0 i) (F i) (B i) (M i) (hB i) (hM i)
      (hFn i) (hFh i) (hun i) (heq i) (U i) (hU0 i) (hU1 i) (hU2 i)
    have hyball : (y : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ ∩ {z | r z ≤ 0} := ⟨hy, y.property.2⟩
    refine ⟨?_, hjet.first y hyball, hjet.second y hyball, ?_⟩
    · simpa only [Real.norm_eq_abs] using hjet.value y hyball
    intro z hz
    have hzball : (z : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ ∩ {z | r z ≤ 0} := ⟨hz, z.property.2⟩
    simpa only [Subtype.dist_eq, dist_eq_norm] using hjet.second_holder y hyball z hzball

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1681

noncomputable section WrapFile1682
open Set Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_periodic_schauder_data (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ d : PeriodicSchauderData e b r hΩD α ell Λ N,
      ‖d.jets‖ ≤ C*(d.forcingBound+‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖) := by
  let I := PeriodicSchauderData e b r hΩD α ell Λ N
  exact periodic_schauder_family hm e b hK r hr hrp hbounded hreg
    hα hα1 hell hΛ hN
    (fun d : I => d.coefficient) (fun d => d.coefficient_continuous)
    (fun d => d.coefficient_symmetric) (fun d => d.elliptic_lower)
    (fun d => d.elliptic_upper) (fun d => d.coefficient_norm) (fun d => d.coefficient_holder)
    (fun d => d.solution) (fun d => d.solution_smooth) (fun d => d.solution_periodic)
    (fun d => d.solution_zero) (fun d => d.forcing) (fun d => d.forcingBound)
    (fun d => ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖) (fun d => d.forcingBound_nonneg)
    (fun d => norm_nonneg _) (fun d => d.forcing_norm) (fun d => d.forcing_holder)
    (fun d => d.solution_bound) (fun d => d.equation) (fun d => d.jets)
    (fun d => d.jets_value) (fun d => d.jets_first) (fun d => d.jets_second)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_periodic_schauder (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N*dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → LatticePeriodic e b u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B*dist x y^α) →
      (∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ‖U‖ ≤ C*(B+‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖) := by
  obtain ⟨C, hC, hdata⟩ := uniform_periodic_schauder_data hm e b hK r hr hrp hbounded hreg
    (hΩD := hΩD) hα hα1 hell hΛ hN
  refine ⟨C, hC, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hup hu0 F B hB hFn hFh heq U hU0 hU1 hU2
  exact hdata {
    coefficient := A
    coefficient_continuous := hA
    coefficient_symmetric := hAs
    elliptic_lower := hAl
    elliptic_upper := hAu
    coefficient_norm := hAn
    coefficient_holder := hAh
    solution := u
    solution_smooth := hu
    solution_periodic := hup
    solution_zero := hu0
    forcing := F
    forcingBound := B
    forcingBound_nonneg := hB
    forcing_norm := hFn
    forcing_holder := hFh
    equation := heq
    jets := U
    jets_value := hU0
    jets_first := hU1
    jets_second := hU2 }

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1682

noncomputable section WrapFile1319
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.exists_smoothPathSolution_of_closed_contDiff
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hB₀p : LatticePeriodic e b B₀)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β : ℝ}
    {s : ℕ → SmoothPathSolution e b r B₀ F₀ F₁} {t : ℝ}
    (L : BanachPathLimit e b r B₀ F₀ F₁ hΩD β s t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfour : ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value))
      {x | r x ≤ 0}) :
    ∃ S : SmoothPathSolution e b r B₀ F₀ F₁, S.t = t ∧
      ∀ x : {x | r x ≤ 0}, B₀ x + S.u x = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := by
  obtain ⟨g, hg, hgp, hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_extension_regular_sublevel_equiv
    (m := n*4) (by omega) (flattenFourSlots n).symm.toContinuousLinearEquiv e b hC
    r hr hrp hbounded hreg (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) L.periodic hfour
  have heq : ∀ x : {x | r x ≤ 0}, g x = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := by
    intro x
    simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using hgeq x x.property
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  have hjets := OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure L.value g
    (hg.of_le (by norm_num)) heq
  have hfield (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots L.value) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots L.value g x (hjets.2 x).symm
  have hactual (x : {x | r x ≤ 0}) :
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) = densityPath F₀ F₁ t x ∧
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef := by
    simpa only [hfield x] using L.admissible x
  have hfun : (fun y => B₀ y + (g y - B₀ y)) = g := by
    funext y
    ring
  refine ⟨{
    t := t
    parameter := ht
    u := fun x => g x - B₀ x
    smooth := hg.sub hB₀
    periodic := ?_
    zero := ?_
    positive := ?_
    equation := ?_
  }, rfl, ?_⟩
  · intro x l
    change g (e.symm ((e x).1 + (l : P), (e x).2)) -
      B₀ (e.symm ((e x).1 + (l : P), (e x).2)) = g x - B₀ x
    rw [hgp x l, hB₀p x l]
  · intro x hx
    exact sub_eq_zero.mpr ((heq ⟨x, hx.le⟩).trans (L.boundary ⟨x, hx.le⟩ hx))
  · intro x hx
    rw [hfun]
    exact (hactual ⟨x, hx.le⟩).2
  · intro x hx
    rw [hfun]
    exact (hactual ⟨x, hx.le⟩).1
  · intro x
    change B₀ x + (g x - B₀ x) = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x
    calc
      B₀ x + (g x - B₀ x) = g x := by ring
      _ = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := heq x

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1319

noncomputable section WrapFile0717
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combined_fiber_energy_lattice_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηpos : ∀ z, 0 ≤ η z)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hcommon : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 →
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hspatial : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection n s ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x)))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hfaceA : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) A B u z) ≤
        |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
  let S := (euclideanLatticeCell c L a b) ∩ {x | r x < 0}
  let P := OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u
  let D := fun x => OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)
  let J := fun x => OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)
  let U := fun x => u x * (A x 0 0).re
  have hbox : MeasurableSet (euclideanLatticeCell c L a b) :=
    measurableSet_euclideanLatticeCell c L a b
  have hS : MeasurableSet S := hbox.inter (isOpen_lt hr.continuous continuous_const).measurableSet
  have hb : Bornology.IsBounded S := (isBounded_euclideanLatticeCell c L a b).subset inter_subset_left
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hP : Continuous P := OAI.Analysis.PDE.Green.continuous_spatialPencilEnergyDensity e hB hu
  have hD : Continuous D := by
    simpa only [D] using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hJ : Continuous J := OAI.Analysis.PDE.Green.continuous_current_pairing e hA.continuous hu
  have hU : Continuous U := hu.continuous.mul (OAI.Analysis.PDE.Green.continuous_current_mass hA.continuous)
  have hΔ : Continuous (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x)) :=
    (OAI.Analysis.PDE.Green.continuous_time_laplacian e he hη).comp (OAI.Analysis.PDE.Green.timeProjection n s).continuous
  have hηc : Continuous (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)) :=
    hη.continuous.comp (OAI.Analysis.PDE.Green.timeProjection n s).continuous
  have hIP : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hP)
  have hIU : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hU)
  have hID : IntegrableOn (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hD)
  have hIJ : IntegrableOn (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hJ)
  have hgreen := current_time_test_lattice_localized_bound e he c L a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hε hG hW hboundary hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) -
    ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x‖ ≤ |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) =
      ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_lattice_localized e he c L a b hab
      hr hu hB hη hreg hcommon hspatial hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    by_cases hz : η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
    · simp only [hz, zero_mul]
    · dsimp only [D]
      rw [hBdet x hx hz, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) ≤
      ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    by_cases hz : η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
    · simp only [hz, zero_mul, mul_zero, le_refl]
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx hz) x
      (hDpos x hx hz) hlam (hequation x hx hz) (hann x hx hz)
    change lam⁻¹ * (η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) ≤ η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x
    calc
      _ = η (OAI.Analysis.PDE.Green.timeProjection n s x) * (lam⁻¹ * D x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (hηpos _)
  have hsplit : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) =
      -(∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) +
        lam⁻¹ * (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) := by
    calc
      _ = ∫ x in S, -(Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) +
          lam⁻¹ * (Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, U, P]
        ring
      _ = _ := by
        have hiu : IntegrableOn (fun x => -(Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x)) S :=
          hIU.neg
        have hip : IntegrableOn (fun x => lam⁻¹ * (Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x)) S :=
          hIP.const_mul lam⁻¹
        rw [integral_add hiu hip, integral_neg, integral_const_mul]
  have hfull : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) ≤ |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
    rw [hsplit, henergy]
    have hnorm := OAI.Analysis.PDE.Green.reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (OAI.Analysis.PDE.Green.continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S,
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) ≤ _
  rw [← OAI.Analysis.PDE.Green.integral_set_time_weight hS _ hIF]
  exact hfull

end OAI.Analysis.PDE.Concentration
end
end WrapFile0717

noncomputable section WrapFile0222
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem brInteriorCycles_dual_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {p : ℝ} (hp : 1 < p) {C : ℝ}
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (brInteriorCycles δ J g) (ENNReal.ofReal (p / (p - 1))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume)
    (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (brInteriorCycles δ J f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ hJ) (hasCompactSupport_brInteriorSymbol hδ J)
  have hfp : MemLp (brInteriorCycles δ J f) (ENNReal.ofReal p) volume := by
    have H := (eLpNorm_brInteriorCycles_le hδ hJ f hp1 ENNReal.ofReal_ne_top).trans
      (mul_le_mul' hkernel le_rfl)
    exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)
  apply eLpNorm_le_of_schwartz_pairing hp hfp
  intro g
  rw [brInteriorCycles_integral_pairing hδ hJ f g]
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        eLpNorm (brInteriorCycles δ J g) (ENNReal.ofReal (p / (p - 1))) volume :=
      enorm_integral_mul_le_eLpNorm volume f.continuous.aestronglyMeasurable
        (continuous_brInteriorCycles hδ hJ g).aestronglyMeasurable hpq
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :=
      mul_le_mul' le_rfl (hbound g)
    _ = _ := by ring

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0222
