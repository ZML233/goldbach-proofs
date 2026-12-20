import Mathlib.Analysis.Matrix.Order
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part043
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part046
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part048
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part050

noncomputable section WrapFile1499
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetsFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetsFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetsSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetsSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compactBoundaryLift_zero (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) : compactBoundaryLift e R h x = 0 := by
  simp only [compactBoundaryLift, regularizedBoundaryLift_zero e _ hx, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_compactBoundaryLift_zero (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (compactBoundaryLift e R h) x = 0 := by
  have hf := hasFDerivAt_regularizedBoundaryLift_boundary e he h hx
  have hp := ((contDiff_radialCutoff R).differentiable (by simp) x).hasFDerivAt.mul hf
  change fderiv ℝ (radialCutoff R * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) x = 0
  simpa only [regularizedBoundaryLift_zero e _ hx, zero_smul, smul_zero, add_zero] using hp.fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      (radialCutoff R x * OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  have hf := (hasFDerivAt_regularizedBoundaryLift_boundary e he h hx).fderiv
  have hh := OAI.Analysis.PDE.Nonlinear.cutoff_hessian (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (by norm_num))
    (contDiff_regularizedBoundaryLift hα hαone e he h) x
  change fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff R y *
    regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y)) x = _
  rw [hh, fderiv_fderiv_regularizedBoundaryLift_boundary hα e he h x hx]
  ext v w
  simp [OAI.Analysis.PDE.Nonlinear.cutoffCommutator, regularizedBoundaryLift_zero e _ hx, hf,
    smul_eq_mul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_compactBoundaryLift_supported_boundary (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  rw [hessian_compactBoundaryLift_boundary hα hαone e he R h x hx]
  by_cases hxr : ‖x‖ ≤ R
  · rw [radialCutoff_one hR hxr, one_mul]
  · rw [hs x (lt_of_not_ge hxr), mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (k : Fin m) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : x k = 0) :
    laplacian (compactBoundaryLift (EuclideanSpace.single k 1) R h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x := by
  have hinner : inner ℝ (EuclideanSpace.single k 1) x = 0 := by
    simpa [EuclideanSpace.inner_single_left] using hx
  rw [laplacian_eq_normal_boundary k _
    (contDiff_compactBoundaryLift hα hαone _ (by simp) R h)
    (fun y hy ↦ compactBoundaryLift_zero _ R h y (by simpa [EuclideanSpace.inner_single_left] using hy)) x hx]
  rw [hessian_compactBoundaryLift_supported_boundary hα hαone _ (by simp) hR h hs x hinner]
  simp [ContinuousLinearMap.smulRight_apply]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1499

noncomputable section WrapFile1562
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace
open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directional_fderiv_oscillation {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (x z e : E) :
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x - fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z‖ * ‖e‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x -
      fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z) w =
      (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z) w e := by
    simp only [sub_apply]
    rw [show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e x,
      show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e z]
  rw [he]
  exact (ContinuousLinearMap.le_opNorm₂ _ w e).trans_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_remainder_of_tangent_rows (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 → ∀ w,
      |inner ℝ (H w) e| ≤ M * ‖w‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  have hall (w e : E) (he : inner ℝ ν e = 0) :
      |inner ℝ (H w) e| ≤ (M * ‖w‖) * ‖e‖ := by
    exact linear_form_tangent_bound (innerSL ℝ (H w)) ν (hrow · · · w) e he
  have hh := normal_remainder_operator_norm H hν hH hM hM
    (fun w e _ he => hall w e he)
    (fun e he => by simpa only [hν, mul_one] using hall ν e he)
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_normal_remainder_of_tangent_differentials
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {ν x z : E} (hν : ‖ν‖ = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x -
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z‖ ≤ M) :
    let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  dsimp only
  let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
  have hH : H.toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hu x).sub (fderiv_gradient_isSymmetric hu z)
  apply normal_remainder_of_tangent_rows H hν hH hM
  intro e he hνe w
  have hid : inner ℝ (H w) e =
      (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x -
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z) w := by
    simp only [H, sub_apply, inner_sub_left, inner_fderiv_gradient_at hu.contDiffAt]
    rw [show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e x,
      show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e z]
  rw [hid]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (hrow e he hνe) (norm_nonneg _))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1562

noncomputable section WrapFile1563
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flat_hessian_approach_remainder {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    {ν z : E} (hν : ‖ν‖ = 1) (hz : ‖z‖ < 1) (hνz : inner ℝ ν z = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ ν y = 0 → u y = 0)
    {h κ A B a b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hexp : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ ν y →
        |fderiv ℝ u y e - fderiv ℝ (fderiv ℝ u) z ν e * inner ℝ ν y| ≤
          A * h ^ a * inner ℝ ν y)
    (hint : ∀ y ∈ Metric.closedBall (z + h • ν) (κ * h / 2),
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) (z + h • ν)‖ ≤
        B * (‖y - (z + h • ν)‖ / h) ^ b) :
    let H := fderiv ℝ (gradient u) (z + h • ν) - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤
      8 * ((8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b))) := by
  apply hessian_normal_remainder_of_tangent_differentials (hu.of_le (by norm_num)) hν
    (by positivity)
  intro e he hνe
  have hφ : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) e
  have hφzero : ∀ᶠ y in 𝓝 z, inner ℝ ν y = 0 → OAI.Analysis.PDE.Dirichlet.directionalDerivative u e y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)]
      with y hy hflat
    change fderiv ℝ u y e = 0
    exact flat_boundary_first_jet (hu.differentiable (by norm_num)) hν
      (by simpa using hy) hflat hνe hzero
  apply fderiv_approaches_zero_trace hν hνz hh hh1 hκ hκ1 hA hB ha hb
    (hφ.differentiable (by norm_num) z) hφzero
    (fun y _ => hφ.differentiable (by norm_num) y)
  · intro y hy hyν
    have hd : fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z ν =
        fderiv ℝ (fderiv ℝ u) z ν e := OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) ν e z
    simpa only [OAI.Analysis.PDE.Dirichlet.directionalDerivative, hd] using hexp e he hνe y hy hyν
  · intro y hy
    apply (directional_fderiv_oscillation (hu.of_le (by norm_num)) y (z + h • ν) e).trans
    exact (mul_le_mul_of_nonneg_right (hint y hy) (norm_nonneg e)).trans
      (mul_le_of_le_one_right (by positivity) he)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1563

noncomputable section WrapFile1386
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance schauderCurvatureSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance schauderCurvatureSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance schauderCurvatureHessianGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance schauderCurvatureHessianSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartCurvature_lipschitz_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartCurvature_norm_linear
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖chartCurvature u G z‖ ≤ L*N := by
  exact (hessian_linear_comp_norm _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1386

noncomputable section WrapFile1258
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Green

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_weighted_energy_lower
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (a j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) =
      -(∫ x in Icc a b, 2 * u x * (x j - b j) * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ :=
    fun i x ↦ if i = j then x j - b j else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa [F] using (contDiff_apply ℝ (fun _ => ℝ) j).sub
        (contDiff_const : ContDiff ℝ 1 (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ b j))
    · simpa only [F, ite_eq_right hi] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ)))
  have hdF (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 1 := by
    have hj : HasFDerivAt (F j)
        (ContinuousLinearMap.proj j : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) x := by
      simpa [F] using
        (ContinuousLinearMap.proj j : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ).hasFDerivAt.sub_const (b j)
    rw [Finset.sum_eq_single j]
    · rw [hj.fderiv]
      simp
    · intro i _ hij
      simp [F, hij]
    · simp
  have hdu (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ (fun y ↦ u y ^ 2) x (Pi.single j 1) =
        2 * u x * fderiv ℝ u x (Pi.single j 1) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hid := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF (hu.pow 2) (by
    intro i y hy
    by_cases hij : i = j
    · subst i
      simp [F, hzero y hy]
    · simp [F, hij])
  simp only [hdF, mul_one] at hid
  convert hid using 2
  congr 1
  funext x
  simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdu]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_poincare_lower
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (a j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) ≤
      4 * (b j - a j) ^ 2 * (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) := by
  let d := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hd : Continuous d := OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)
  have hsq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) :=
    (hu.continuous.pow 2).integrableOn_Icc
  have hdsq : IntegrableOn (fun x ↦ d x ^ 2) (Icc a b) := (hd.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun x ↦ -(2 * u x * (x j - b j) * d x)) (Icc a b) :=
    ((((continuous_const.mul hu.continuous).mul ((continuous_apply j).sub continuous_const)).mul
      hd).neg).integrableOn_Icc
  have hbnd (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Icc a b) :
      -(2 * u x * (x j - b j) * d x) ≤
        (1 / 2 : ℝ) * u x ^ 2 + 2 * (b j - a j) ^ 2 * d x ^ 2 := by
    have ht : 0 ≤ b j - x j := sub_nonneg.mpr (hx.2 j)
    have htL : b j - x j ≤ b j - a j := sub_le_sub_left (hx.1 j) _
    have hL : (x j - b j) ^ 2 ≤ (b j - a j) ^ 2 := by
      nlinarith [pow_le_pow_left₀ ht htL 2]
    have hs := sq_nonneg (u x + 2 * (x j - b j) * d x)
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (d x))
    nlinarith
  have hi := setIntegral_mono_on hw
    ((hsq.const_mul (1 / 2 : ℝ)).add (hdsq.const_mul (2 * (b j - a j) ^ 2)))
    measurableSet_Icc hbnd
  simp only [Pi.add_apply] at hi
  rw [integral_neg, ← cell_weighted_energy_lower a b hab j hu hzero,
    integral_add (hsq.const_mul (1 / 2 : ℝ))
      (hdsq.const_mul (2 * (b j - a j) ^ 2)), integral_const_mul, integral_const_mul] at hi
  change (∫ x in Icc a b, u x ^ 2) ≤
    4 * (b j - a j) ^ 2 * (∫ x in Icc a b, d x ^ 2)
  linarith

section Indicator
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indicatorL2 (s : Set X) (hs : MeasurableSet s) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  fieldMultiplierCLM (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E)
    (aestronglyMeasurable_const.indicator hs)
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · simp only [indicator_of_notMem hx, norm_zero, zero_le_one])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indicatorL2_ae (s : Set X) (hs : MeasurableSet s) (u : Lp E 2 μ) :
    indicatorL2 s hs u =ᵐ[μ] s.indicator u := by
  filter_upwards [fieldMultiplierCLM_ae (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E)
    (aestronglyMeasurable_const.indicator hs) (M := 1)
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · simp only [indicator_of_notMem hx, norm_zero, zero_le_one]) u] with x hx
  rw [show indicatorL2 s hs u x = (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E) x (u x) from hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

end Indicator

section IndicatorEnergy
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sq_indicatorL2
    (s : Set X) (hs : MeasurableSet s) (u : Lp E 2 μ) :
    ‖indicatorL2 s hs u‖ ^ 2 = ∫ x in s, ‖u x‖ ^ 2 ∂μ := by
  have hn : ‖indicatorL2 s hs u‖ ^ 2 = ∫ x, ‖indicatorL2 s hs u x‖ ^ 2 ∂μ := by
    simpa only [Lp.toLp_coeFn] using OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral (Lp.memLp (indicatorL2 s hs u))
  rw [hn]
  calc
    _ = ∫ x, s.indicator (fun y ↦ ‖u y‖ ^ 2) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [indicatorL2_ae s hs u] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    _ = _ := integral_indicator hs
end IndicatorEnergy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.strip_energy
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (ha : a j = 0) :
    (∫ x in Icc a b, (p.1 x) ^ 2) ≤ 4 * (b j) ^ 2 * ‖p.2‖ ^ 2 := by
  have hc : IsClosed {q : H1Pair m |
      ‖indicatorL2 (Icc a b) measurableSet_Icc q.1‖ ^ 2 ≤ 4 * (b j) ^ 2 * ‖q.2‖ ^ 2} :=
    isClosed_le (((indicatorL2 (Icc a b) measurableSet_Icc).continuous.comp continuous_fst).norm.pow 2)
      (continuous_const.mul (continuous_snd.norm.pow 2))
  have hbound : ‖indicatorL2 (Icc a b) measurableSet_Icc p.1‖ ^ 2 ≤
      4 * (b j) ^ 2 * ‖p.2‖ ^ 2 := by
    apply closure_minimal (s := smoothH1Graph {x | 0 < x j}) _ hc hp
    rintro q ⟨u, hu, hs, hsub, rfl⟩
    change ‖indicatorL2 (Icc a b) measurableSet_Icc (smoothH1Pair u hu hs).1‖ ^ 2 ≤ _
    rw [norm_sq_indicatorL2]
    have hv : (∫ x in Icc a b, ‖(smoothH1Pair u hu hs).1 x‖ ^ 2) =
        ∫ x in Icc a b, u x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (smoothH1Pair_value_ae u hu hs)] with x hx
      simp only [hx, Real.norm_eq_abs, sq_abs]
    rw [hv]
    have hz : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        u (j.insertNth (a j) y) = 0 := by
      intro y _
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := hsub h
      simp [ha] at hh
    have hP := cell_poincare_lower a b hab j (hu.of_le (by simp)) hz
    rw [ha, sub_zero] at hP
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hd : Integrable (fun x ↦ ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm
        ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).aestronglyMeasurable)).mp
        ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
          (hasCompactSupport_cellGradient hs))
    calc
      _ ≤ ∫ x in Icc a b, ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2 := by
        apply setIntegral_mono_on
          ((OAI.Analysis.PDE.Green.continuous_directional (hu.of_le (by simp)) _).pow 2).integrableOn_Icc
          hd.integrableOn measurableSet_Icc
        intro x _
        simpa only [Real.norm_eq_abs, sq_abs, OAI.Analysis.PDE.Variational.cellGradient, WithLp.ofLp_toLp, Pi.pow_apply] using
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (OAI.Analysis.PDE.Variational.cellGradient u x) j) 2
      _ ≤ ∫ x, ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2 :=
        setIntegral_le_integral hd (ae_of_all _ fun x ↦ sq_nonneg _)
      _ = ‖(smoothH1Pair u hu hs).2‖ ^ 2 := by
        symm
        exact OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral
          ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
            (hasCompactSupport_cellGradient hs))
  rw [norm_sq_indicatorL2] at hbound
  simpa only [Real.norm_eq_abs, sq_abs] using hbound

end OAI.Analysis.PDE.Weak
end
end WrapFile1258

noncomputable section WrapFile1546
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_chart_tangent_expansion {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |fderiv ℝ (fun y => u (G y) - B (G y)) x e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := log_equation_boundary_remainder_expansion (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := exists_uniform_chart_field_bounds hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ closedHalfBall v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ closedHalfBall v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      fieldDerivative (fun y => u y - B y) (chartTangentField G P e) (G z) = 0 := by
    rw [chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply flat_boundary_first_jet_of_local_zero
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (chartTangentField G P e) u B f hu hB
    (contDiff_chartTangentField hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z hz hvz r hr hr1 x hx hxv
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hxc : x ∈ closedHalfBall v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  simpa only [chart_field_normal_eq hG hP (hu.sub hB) e v z (hinv z hzc),
    chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e x ((hinv x hxc).eq_of_nhds)]
    using hn z hz hvz r hr hr1 x hx hxv

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1546

noncomputable section WrapFile1506
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_cutoff_estimate_of_poisson {m : ℕ} (k : Fin m) {α R P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (hPoisson : ∀ v : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ closedBall 0 R → (∀ x, x k = 0 → v x = 0) →
      ∀ H, 0 ≤ H →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian v x - laplacian v y| ≤ H * ‖x - y‖ ^ α) →
        ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ P * H * ‖x - y‖ ^ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x, x k = 0 → u x = 0)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x)
    (hV : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
    let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
        fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by
    funext y
    rfl
  have hactual (x) (hx : 0 ≤ x k) :
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z * u z) x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα hα1 A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x hx) (hV x hx) (fun hne => by rw [hAval]; exact heq x hx hne)
  have hs : tsupport (fun z => χ z * u z) ⊆ closedBall 0 R :=
    tsupport_mul_subset_left.trans hχR
  apply halfspace_small_coefficients k (fun z => χ z * u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα hα1 hP (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · intro x _
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B x
  · intro x _ y _
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x hx y hy
    rw [hactual x hx, hactual y hy]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · exact hPoisson _ (hχ.mul hu) hs (fun x hx => by simp only [hz x hx, mul_zero])
  · nlinarith only [hsmall]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1506

noncomputable section WrapFile1259
noncomputable section
open Set MeasureTheory
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def traceLower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i - r) j t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i + r) j t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceLower_le_traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) : traceLower x j r s ≤ traceUpper x j r t := by
  intro i
  by_cases hij : i = j
  · subst i
    simpa [traceLower, traceUpper] using hst
  · simp only [traceLower, traceUpper, Function.update_of_ne hij]
    linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceBox_volume (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) :
    volume.real (Icc (traceLower x j r s) (traceUpper x j r t)) = (t - s) * (2 * r) ^ m := by
  rw [Measure.real, Real.volume_Icc_pi_toReal (traceLower_le_traceUpper x j hr hst),
    Fin.prod_univ_succAbove _ j]
  simp only [traceLower, traceUpper, Function.update_self]
  have h (i : Fin m) : j.succAbove i ≠ j := j.succAbove_ne i
  simp only [Function.update_of_ne (h _)]
  simp_rw [show ∀ i : Fin m, x (j.succAbove i) + r - (x (j.succAbove i) - r) = 2 * r by
    intro i; ring]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceBox_subset_closedBall (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    (hx : x j = 0) {r s t : ℝ} (hr : 0 ≤ r) (hs : -r ≤ s) (ht : t ≤ r) :
    Icc (traceLower x j r s) (traceUpper x j r t) ⊆ Metric.closedBall x r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hlo := hy.1 i
  have hhi := hy.2 i
  by_cases hij : i = j
  · subst i
    simp only [traceLower, traceUpper, Function.update_self] at hlo hhi
    simp only [Pi.sub_apply, hx, sub_zero]
    exact ⟨hs.trans hlo, hhi.trans ht⟩
  · simp only [traceLower, traceUpper, Function.update_of_ne hij] at hlo hhi
    simp only [Pi.sub_apply]
    constructor <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceBox_positive (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hs : 0 < s) :
    Icc (traceLower x j r s) (traceUpper x j r t) ⊆ {y | 0 < y j} := by
  intro y hy
  have hlo := hy.1 j
  simp only [traceLower, Function.update_self] at hlo
  exact hs.trans_le hlo

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceBox_mono_lower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s s' t : ℝ} (hss : s ≤ s') :
    Icc (traceLower x j r s') (traceUpper x j r t) ⊆
      Icc (traceLower x j r s) (traceUpper x j r t) := by
  apply Icc_subset_Icc _ le_rfl
  intro i
  by_cases hij : i = j
  · subst i
    simpa [traceLower] using hss
  · simp [traceLower, hij]

end OAI.Analysis.PDE.Weak
end
end WrapFile1259

noncomputable section WrapFile1260
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.halfspace_boundary_value_zero_within
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousWithinAt u {x | 0 < x j} x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 := by
  by_contra hne
  let c : ℝ := (u x₀) ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hne)
  have hclt : c < (u x₀) ^ 2 := by dsimp [c]; nlinarith [sq_pos_of_ne_zero hne]
  have hn : {x : OAI.Analysis.PDE.Variational.CellCoordinates m | c < (u x) ^ 2} ∈ 𝓝[{x | 0 < x j}] x₀ :=
    (hu.pow 2).eventually (Ioi_mem_nhds hclt)
  obtain ⟨O, hO, hOsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hO (hU.mem_nhds hxU))
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : ∀ x ∈ Metric.closedBall x₀ r, 0 < x j → x ∈ U ∧ c ≤ (u x) ^ 2 := by
    intro x hx hxpos
    have hxb : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp [r]; linarith)
    have ht := hball hxb
    exact ⟨ht.2, (hOsub ⟨ht.1, hxpos⟩).le⟩
  let D : ℝ := c * (2 * r) ^ m / 2
  have hD : 0 < D := by dsimp [D]; positivity
  let G : ℝ := ‖p.2‖ ^ 2
  have hG : 0 ≤ G := sq_nonneg _
  let t : ℝ := min r (D / (8 * (G + 1)))
  have ht : 0 < t := lt_min hr (div_pos hD (by positivity))
  have htr : t ≤ r := min_le_left _ _
  have htD : t * (8 * (G + 1)) ≤ D :=
    (le_div_iff₀ (by positivity : 0 < 8 * (G + 1))).mp (min_le_right _ _)
  let a₀ := traceLower x₀ j r 0
  let a₁ := traceLower x₀ j r (t / 2)
  let b := traceUpper x₀ j r t
  have hab : a₀ ≤ b := traceLower_le_traceUpper x₀ j hr.le ht.le
  have hsmall : Icc a₁ b ⊆ Icc a₀ b := traceBox_mono_lower x₀ j (by positivity)
  have hsmallball : Icc a₁ b ⊆ Metric.closedBall x₀ r :=
    traceBox_subset_closedBall x₀ j hxj hr.le (by linarith) htr
  have hsmallpos : Icc a₁ b ⊆ {x | 0 < x j} := traceBox_positive x₀ j (half_pos ht)
  have hpint : Integrable (fun x ↦ (p.1 x) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p.1)).mp (Lp.memLp p.1)
  have hmass : volume.real (Icc a₁ b) * c ≤ ∫ x in Icc a₁ b, (p.1 x) ^ 2 := by
    calc
      _ = ∫ _x in Icc a₁ b, c := by simp [Measure.real, smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_ae (continuous_const.integrableOn_Icc) hpint.integrableOn
        filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem measurableSet_Icc] with x hx hxs
        have hl := hclosed x (hsmallball hxs) (hsmallpos hxs)
        rw [hx ⟨hsmallpos hxs, hl.1⟩]
        exact hl.2
  have hmono : (∫ x in Icc a₁ b, (p.1 x) ^ 2) ≤ ∫ x in Icc a₀ b, (p.1 x) ^ 2 :=
    setIntegral_mono_set hpint.integrableOn (ae_of_all _ fun x ↦ sq_nonneg _)
      (ae_of_all _ fun _ hx ↦ hsmall hx)
  have hupper := OAI.Analysis.PDE.Weak.H1Zero.strip_energy j hp a₀ b hab (by simp [a₀, traceLower])
  have hvolume : volume.real (Icc a₁ b) = (t - t / 2) * (2 * r) ^ m :=
    traceBox_volume x₀ j hr.le (by linarith)
  rw [hvolume] at hmass
  have hmain : t * D ≤ 4 * t ^ 2 * G := by
    calc
      _ = ((t - t / 2) * (2 * r) ^ m) * c := by dsimp [D]; ring
      _ ≤ _ := by simpa only [b, traceUpper, Function.update_self, G] using
        hmass.trans (hmono.trans hupper)
  have hcancel : D ≤ 4 * t * G := by nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.halfspace_boundary_value_zero
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousAt u x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 :=
  OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero_within j hp hU hxU hxj hu.continuousWithinAt heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.halfspace_boundary_zero_on
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousOn u U)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    ∀ x ∈ U, x j = 0 → u x = 0 := by
  intro x hx hxj
  exact OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero j hp hU hx hxj
    (hu.continuousAt (hU.mem_nhds hx)) heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.halfspace_boundary_value_zero_of_subset
    (j : Fin (m + 1)) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : Ω ⊆ {x | 0 < x j}) {p : H1Pair m} (hp : p ∈ H1Zero Ω)
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousAt u x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 := by
  have hp' : p ∈ H1Zero {x | 0 < x j} := by
    apply closure_mono (s := smoothH1Graph Ω) (t := smoothH1Graph {x | 0 < x j}) _ hp
    rintro q ⟨v, hv, hs, hsub, rfl⟩
    exact ⟨v, hv, hs, hsub.trans hΩ, rfl⟩
  exact OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero j hp' hU hxU hxj hu heq

end OAI.Analysis.PDE.Weak
end
end WrapFile1260

noncomputable section WrapFile0561
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_normalCutoff_bound_of_fibers {n s : ℕ}
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hr : Continuous r)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hηc : Continuous η) (hηi : Integrable η)
    {M : ℝ}
    (hM : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∀ k : ℕ,
      (∫ y in (fiberEmbedding n s z) ⁻¹' S,
        normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (k : ℕ) :
    (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤
      M * ∫ z, ‖η z‖ := by
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr
  have hi : IntegrableOn (fun x => ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hηc.comp (timeProjection n s).continuous).norm.mul hw)
  have he := integral_set_time_weight hS (fun z => ‖η z‖) hi
  have hreorder : (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) =
      ∫ x in S, ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hreorder, he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _)
      (integral_nonneg (fun y => normalCutoffWeight_nonneg _ _)))) (hηi.norm.const_mul M) ?_
  apply Filter.Eventually.of_forall
  intro z
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM z k) (norm_nonneg (η z))

end OAI.Analysis.PDE.Green
end
end WrapFile0561

noncomputable section WrapFile0660
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_product_boundary_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q₀ q₁ v : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖v x * q₀ x + q₁ x‖ ≤ ε * ‖v x‖ + C * ‖r x‖ := by
  obtain ⟨C₀, hC₀, hc₀⟩ := regular_boundary_compact_bound hK hε hr hq₀ hrne hbound
  obtain ⟨C₁, hC₁, hc₁⟩ := regular_zero_compact_bound hK hr hq₁ hrne hzero
  obtain ⟨V, hV⟩ := (hK.image hv).isBounded.exists_norm_le
  refine ⟨C₀ * max V 0 + C₁, by positivity, ?_⟩
  intro x hx
  have hvx : ‖v x‖ ≤ max V 0 := (hV _ (mem_image_of_mem v hx)).trans (le_max_left _ _)
  calc
    ‖v x * q₀ x + q₁ x‖ ≤ ‖v x‖ * ‖q₀ x‖ + ‖q₁ x‖ := by
      simpa only [norm_mul] using norm_add_le (v x * q₀ x) (q₁ x)
    _ ≤ ‖v x‖ * (ε + C₀ * ‖r x‖) + C₁ * ‖r x‖ := add_le_add (mul_le_mul_of_nonneg_left (hc₀ x hx) (norm_nonneg _)) (hc₁ x hx)
    _ ≤ _ := by nlinarith [norm_nonneg (r x), mul_le_mul_of_nonneg_left hvx hC₀]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalCutoffWeight_weighted_flux_bound {m : ℕ} (a b : Fin (m + 1) → ℝ)
    {r q v : (Fin (m + 1) → ℝ) → ℝ} (hr : Continuous r) (hv : Continuous v)
    {ε C W : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ x ∈ Icc a b, ‖q x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (k : ℕ) :
    ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ε * W + ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C := by
  have hw : Continuous (fun x => ε * (normalCutoffWeight (r x) k * ‖v x‖)) :=
    continuous_const.mul (((continuous_normalCutoffWeight k).comp hr).mul hv.norm)
  have hs : Continuous (fun x => transitionSlope (-((k : ℝ) + 1) * r x) * C) :=
    (continuous_transitionSlope.comp (continuous_const.mul hr)).mul continuous_const
  have hbound : ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ∫ x in Icc a b, ε * (normalCutoffWeight (r x) k * ‖v x‖) +
        transitionSlope (-((k : ℝ) + 1) * r x) * C := by
    apply norm_integral_le_of_norm_le (hw.add hs).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg (r x) k)]
    calc
      _ ≤ normalCutoffWeight (r x) k * (ε * ‖v x‖ + C * ‖r x‖) :=
        mul_le_mul_of_nonneg_left (hq x hx) (normalCutoffWeight_nonneg (r x) k)
      _ = _ := by
        dsimp only [Pi.add_apply]
        rw [← normalCutoffWeight_mul_norm]
        ring
  rw [integral_add hw.integrableOn_Icc hs.integrableOn_Icc, integral_const_mul] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (hW k) hε) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_small_normal_divergence_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r q₀ q₁ v : (Fin (m + 1) → ℝ) → ℝ}
    (hr : ContDiff ℝ 2 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε)
    (hdecomp : ∀ x, (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) = v x * q₀ x + q₁ x)
    (hface : CompatibleBoxFaces a b r F) :
    ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * W := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  obtain ⟨C, _, hC⟩ := regular_product_boundary_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq₀ hq₁ hv hrne hε hzero hbound
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hnorm : Tendsto (fun k : ℕ => ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖)
      atTop (𝓝 ‖∫ x in (Icc a b) ∩ {x | r x < 0}, divF x‖) := by
    simpa only [divF, cutoff_divergence_formula a b hab F hF
      (hr.of_le (by norm_num)) hface] using ht.norm
  have hres := integral_transitionSlope_tendsto_zero (μ := volume) (S := Icc a b)
    hr.continuous (continuous_const : Continuous (fun _ : Fin (m + 1) → ℝ => C)).integrableOn_Icc
  have hright : Tendsto (fun k : ℕ => ε * W +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  apply le_of_tendsto_of_tendsto' hnorm hright
  intro k
  apply normalCutoffWeight_weighted_flux_bound a b hr.continuous hv hε _ hW k
  intro x hx
  dsimp only [q]
  rw [hdecomp]
  exact hC x hx

end OAI.Analysis.PDE.Green
end
end WrapFile0660

noncomputable section WrapFile0662
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinate_weighted_small_divergence_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r q₀ q₁ v : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁) (hv : Continuous v)
    (hrne : ∀ x ∈ e ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in e ⁻¹' Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε)
    (hdecomp : ∀ x, (∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x) =
      v x * q₀ x + q₁ x)
    (hface : CompatibleBoxFaces a b (fun y => r (e.symm y)) (fun i y => F i (e.symm y))) :
    ‖∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))‖ ≤ ε * W := by
  have hc : ContDiff ℝ 2 (fun y => r (e.symm y)) := hr.comp e.symm.contDiff
  have hfc : ∀ i, ContDiff ℝ 1 (fun y => F i (e.symm y)) :=
    fun i => (hF i).comp e.symm.contDiff
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => r (e.symm z)) y w = fderiv ℝ r (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap
      (hr.of_le (by norm_num)) y w
  have hdf (i) (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => F i (e.symm z)) y w =
        fderiv ℝ (F i) (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF i) y w
  have hreg : ∀ y ∈ Icc a b, r (e.symm y) = 0 →
      fderiv ℝ (fun z => r (e.symm z)) y ≠ 0 := by
    intro y hy hyr hz
    apply hrne (e.symm y) (by simpa using hy) hyr
    ext w
    have hh := congrArg (fun Q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => Q (e w)) hz
    simpa only [hdr, e.symm_apply_apply, zero_apply] using hh
  have hweight (k : ℕ) : (∫ y in Icc a b,
      normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) ≤ W := by
    have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun y => normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) (Icc a b)
    rw [← hm]
    simpa only [e.symm_apply_apply] using hW k
  have hdec (y : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y)) =
        v (e.symm y) * q₀ (e.symm y) + q₁ (e.symm y) := by
    simpa only [hdr] using hdecomp (e.symm y)
  have hz := weighted_small_normal_divergence_bound a b hab (fun i y => F i (e.symm y))
    hfc hc (hq₀.comp e.symm.contDiff) (hq₁.comp e.symm.contDiff) (hv.comp e.symm.continuous)
    hreg hε hweight (fun y => hzero (e.symm y)) (fun y => hbound (e.symm y)) hdec hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))) =
      ∫ y in Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)) := by
    simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz

end OAI.Analysis.PDE.Green
end
end WrapFile0662

noncomputable section WrapFile0664
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_weighted_small_divergence_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r q₀ q₁ v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁) (hv : Continuous v)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε)
    (hdecomp : ∀ x, (∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x) =
      v x * q₀ x + q₁ x)
    (hface : CompatibleCellFaces c a b r F) :
    ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤ ε * W := by
  have hdec (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x) =
        v x * q₀ x + q₁ x := by
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hdecomp x
  have hz := coordinate_weighted_small_divergence_bound (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hq₀ hq₁ hv hrne hε hW hzero hbound hdec hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz

section NormalFlux
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ) (r u : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ r x (d i) * realFlux d K u i x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ)
    {r u : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (normalRealFlux d K r u) :=
  ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul
      (contDiff_realFlux d K hK hu i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_normal_decomposition (d : ι → E) (K : ι → ι → E → ℝ)
    (r u v : E → ℝ) (x : E) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) =
      v x * (-normalRealFlux d K r u x) + u x * normalRealFlux d K r v x := by
  calc
    _ = u x * normalRealFlux d K r v x - v x * normalRealFlux d K r u x := by
      simp only [normalRealFlux, secondGreenFlux, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by ring

end NormalFlux

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_cell_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hnormal : ∀ x, r x = 0 →
      ‖normalRealFlux (fun i => EuclideanSpace.single i 1) K r u x‖ ≤ ε)
    (hface : CompatibleCellFaces c a b r
      (secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ ε * W := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -normalRealFlux d K r u x) :=
    (contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (contDiff_normalRealFlux d K hK hr hv)
  have he := euclidean_weighted_small_divergence_bound c a b hab (secondGreenFlux d K u v)
    (contDiff_secondGreenFlux d K hK hu hv) hr hq₀ hq₁ hv.continuous hrne hε hW
    (by intro x hx; rw [huz x hx, zero_mul])
    (by intro x hx; simpa only [norm_neg] using hnormal x hx)
    (secondGreenFlux_normal_decomposition d K r u v) hface
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)‖ ≤ ε * W at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using he

end OAI.Analysis.PDE.Green
end
end WrapFile0664

noncomputable section WrapFile0666
noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realCoefficients_bilinear {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ η : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * η q)) =
      ((star (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) ᵥ* A) ⬝ᵥ OAI.Analysis.Calculus.Quaternion.gradientMap e η).re := by
  simp only [dotProduct, Matrix.vecMul, OAI.Analysis.Calculus.Quaternion.gradientMap, Pi.star_apply, star_sum,
    Quaternion.star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, OAI.OLinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul, OAI.Analysis.Calculus.Quaternion.realCoefficients,
    Fintype.sum_prod_type, smul_eq_mul]
  symm
  calc
    _ = ∑ j, ∑ i, ∑ α, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      ring
    _ = ∑ i, ∑ j, ∑ α, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ α, ∑ j, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalRealFlux_quaternion {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x =
      ((star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x) ⬝ᵥ OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x).re := by
  change normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x =
    ((star (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun p => fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p))) ᵥ* A x) ⬝ᵥ
      OAI.Analysis.Calculus.Quaternion.gradientMap e (fun p => fderiv ℝ u x (OAI.Analysis.PDE.Dirichlet.coordinateVector p))).re
  rw [← realCoefficients_bilinear]
  simp only [normalRealFlux, realFlux, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_quaternion_re_le (q : Quaternion ℝ) : ‖q.re‖ ≤ ‖q‖ := by
  simpa only [Quaternion.inner_def, star_one, mul_one, norm_one, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) q (1 : Quaternion ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_dotProduct_norm_le {ι : Type*} [Fintype ι]
    (u v : ι → Quaternion ℝ) :
    ‖u ⬝ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
  classical
  calc
    _ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalRealFlux_norm_le {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
      (n : ℝ) * ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ * ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ := by
  rw [normalRealFlux_quaternion]
  exact (norm_quaternion_re_le _).trans (by
    simpa using quaternion_dotProduct_norm_le
      (star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalRealFlux_bound {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    {ε G : ℝ} (hrow : ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G) :
    ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
      (n : ℝ) * ε * G := by
  apply (normalRealFlux_norm_le e A r u x).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hrow hgrad (norm_nonneg _) ((norm_nonneg _).trans hrow)) (Nat.cast_nonneg n)

end OAI.Analysis.PDE.Green
end
end WrapFile0666

noncomputable section WrapFile0671
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_cell_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hrow : ∀ x, r x = 0 → ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ∀ x, r x = 0 → ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ (n : ℝ) * ε * G * W := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
        (n : ℝ) * ε * G := normalRealFlux_bound e A r u x (hrow x hx) (hgrad x hx)
  have h := real_operator_second_green_cell_bound c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hrne huz
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hn hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

end OAI.Analysis.PDE.Green
end
end WrapFile0671

noncomputable section WrapFile0672
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem current_time_test_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ W)
    (hrow : ∀ x, r x = 0 → ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ∀ x, r x = 0 → ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x)))) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        (n + 1 : ℕ) * ε * G * W := by
  have h := quaternion_current_second_green_cell_bound e c a b hab hA hAh hdiv hu
    (hη.comp (timeProjection n s).contDiff) hr hrne huz hε hG hW hrow hgrad hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
        Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h

end OAI.Analysis.PDE.Green
end
end WrapFile0672

noncomputable section WrapFile0673
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reverse_sub_le_of_norm_sub_le {x y c : ℝ} (h : ‖x - y‖ ≤ c) : y - x ≤ c := by
  have hh := neg_le_abs (x - y)
  rw [← Real.norm_eq_abs] at hh
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combined_fiber_energy_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηi : Integrable η) (hηpos : ∀ z, 0 ≤ η z)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G M : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hM : ∀ z k, (∫ y in (fiberEmbedding n s z) ⁻¹' (euclideanCoordinates c ⁻¹' Icc a b),
      normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (hrow : ∀ x, r x = 0 → ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ∀ x, r x = 0 → ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    (hfaceA : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) A B u z) ≤
        (n + 1 : ℕ) * ε * G * M * ∫ z, ‖η z‖ := by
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
  have hW (k : ℕ) : (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ M * ∫ z, ‖η z‖ :=
    weighted_normalCutoff_bound_of_fibers hbox (isBounded_euclidean_cell c a b)
      hr.continuous hη.continuous hηi hM k
  have hgreen := current_time_test_bound e he c a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hrne huz hε hG hW hrow hgrad hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) -
    ∫ x in S, η (timeProjection n s x) * J x‖ ≤
      (n + 1 : ℕ) * ε * G * (M * ∫ z, ‖η z‖) at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) =
      ∫ x in S, η (timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_cell e he c a b hab hr hu hB hη
      hrne huz hcommon (fun x hx t ht => spatial_hessian_segment_posSemidef e hB2 hu2 x
        (hBpos x hx) (hDpos x hx).posSemidef ht) hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    dsimp only [D]
    rw [hBdet x hx, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (timeProjection n s x) * D x) ≤
      ∫ x in S, η (timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx) x
      (hDpos x hx) hlam (hequation x hx) (hann x hx)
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
      combinedEnergyDensity e lam A B u x) ≤ (n + 1 : ℕ) * ε * G * (M * ∫ z, ‖η z‖) := by
    rw [hsplit, henergy]
    have hnorm : (∫ x in S, η (timeProjection n s x) * J x) -
        (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) ≤
          (n + 1 : ℕ) * ε * G * (M * ∫ z, ‖η z‖) :=
      reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)) ≤ _
  rw [← integral_set_time_weight hS _ hIF]
  simpa only [mul_assoc] using hfull

end OAI.Analysis.PDE.Green
end
end WrapFile0673

noncomputable section WrapFile1590
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H*(2*R+1)^α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R+1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R+1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R+1)]
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x-z‖ ≤ 2*R+1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x z
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx), norm_zero]
    positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, ‖B x‖ ≤ θ)
    (hB : ∀ x y, ‖B x-B y‖ ≤ M*‖x-y‖^α)
    (hLu : ∀ x y,
      |nondivergenceOperator (fun z => 1-B z) u x - nondivergenceOperator (fun z => 1-B z) u y| ≤ F*‖x-y‖^α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x y, |laplacian u x-laplacian u y| ≤ K*‖x-y‖^α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ C*K*‖x-y‖^α)
    (hsmall : C*(m:ℝ)*m*(θ+M*(2*R+1)^α) ≤ 1/2) :
    ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ 2*C*F*‖x-y‖^α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) univ α (C*F) H₀
    (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))), ∀ y ∈ univ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α) →
      ∀ x ∈ univ, ∀ y ∈ univ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ (C*F+H/2)*‖x-y‖^α := by
    intro H hH hh
    have hsup := fullspace_hessian_bound_of_support k u hR hα hH hs (fun x y => hh x trivial y trivial)
    have hforce := laplacian_perturbation_holder_on B u univ hθ hM hH
      (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      (fun x _ => hclose x) (fun x _ y _ => hB x y) (fun x _ => hsup x) hh (fun x _ y _ => hLu x y)
    have hest := hPoisson (F+(m:ℝ)*m*(θ*H+M*(H*(2*R+1)^α))) (by positivity)
      (fun x y => hforce x trivial y trivial)
    intro x _ y _
    apply (hest x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x y
  simpa only [mul_assoc] using hfinal hstep x trivial y trivial

end OAI.Analysis.PDE.Schauder
end
end WrapFile1590

noncomputable section WrapFile1591
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P*(m:ℝ)*m*‖B‖*(1+(2*R+1)^α) ≤ 1/2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, χ x ≠ 0 → nondivergenceOperator (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ)-B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z*u z)) x - fderiv ℝ (fderiv ℝ (fun z => χ z*u z)) y‖ ≤
          2*P*‖G‖*‖x-y‖^α := by
  obtain ⟨P, hP, hPoisson⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu F U V hU hV heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ)-B
  let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by funext y; rfl
  have hactual (x) : nondivergenceOperator (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z*u z) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα.le hα1.le A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x) (hV x) (fun hn => by rw [hAval]; exact heq x hn)
  have hs : tsupport (fun z => χ z*u z) ⊆ closedBall 0 R := tsupport_mul_subset_left.trans hχR
  apply fullspace_small_coefficients k (fun z => χ z*u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα.le hα1.le hP.le (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B
  · intro x y
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x y
    rw [hactual, hactual]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · intro K hK hLap x y
    exact hPoisson _ ((hχ.mul hu).of_le (by norm_num)) hχc.mul_right K hK hLap y x
  · nlinarith only [hsmall]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1591

noncomputable section WrapFile1419
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operatorCoordinateMatrix_eq_toMatrix {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : A.toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n × Fin s) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n × Fin s) ℝ).toBasis := by
  apply Matrix.ext
  intro i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  change inner ℝ (A (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) =
    inner ℝ (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (A (OAI.Analysis.PDE.Dirichlet.coordinateVector j))
  exact hA _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operatorCoordinateMatrix_posSemidef {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ inner ℝ (A x) x) : (OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix A).PosSemidef := by
  rw [operatorCoordinateMatrix_eq_toMatrix A hA]
  exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hpos⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operatorCoordinateMatrix_posDef {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) : (OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps := operatorCoordinateMatrix_posSemidef A hA hn
  apply hps.posDef_iff_isUnit.mpr
  rw [operatorCoordinateMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1419

noncomputable section WrapFile1420
open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance euclideanCoefficientMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance euclideanCoefficientMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def euclideanCoefficientMatrix : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A i j := inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  map_add' A B := by
    ext i j
    exact inner_add_left _ _ _
  map_smul' c A := by
    ext i j
    exact real_inner_smul_left _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanCoefficientMatrix_eq_toMatrix (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    euclideanCoefficientMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  exact hA _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanCoefficientMatrix_posDef (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) :
    (euclideanCoefficientMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps : (euclideanCoefficientMatrix A).PosSemidef := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hn⟩
  apply hps.posDef_iff_isUnit.mpr
  rw [euclideanCoefficientMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_eq_nondivergenceOperator
    (A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace A u x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (A y)) u x := by
  rw [OAI.Analysis.PDE.Elliptic.ellipticTrace, OAI.Analysis.PDE.Nonlinear.trace_comp_eq_coordinate_contraction
    (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold nondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hu]
  rfl

end OAI.Analysis.PDE.Schauder
end
end WrapFile1420
