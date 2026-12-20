import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part068
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part069
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part070
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part071
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part073

noncomputable section WrapFile1595
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affine_fullspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)),
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)),
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨B, hB, hb⟩ := fullspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn x₀ u hu H M hH hM hbound hh x hx
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by simp)).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z
  have h2 := hess z
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCJ : J ≤ C := by dsimp only [C]; nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C]; linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1595

noncomputable section WrapFile1593
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorNestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorNestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := fullspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu F H M hH hM hbound hh heq
  have hwbound : ∀ x, |η x * u x| ≤ M := by
    intro x
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x) (hbound x (subset_closure hn))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout

end OAI.Analysis.PDE.Schauder
end
end WrapFile1593

noncomputable section WrapFile1596
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_interior_local_jet_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧
      r < ρ / (2 * Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
        (∀ x, ∀ y,
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ,
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ,
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by simp)
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by simp)
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hx2 : x ∈ ball (0 : E) (1/2) := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds hx2
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  obtain ⟨P, hP, hlocal⟩ := fullspace_nested_cutoff_schauder hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  let ρ' := min 1 (ρ / (2 * Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear₂ : r < ρ / (2 * Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrnear₂.trans_le
    (div_le_div_of_nonneg_left hρ.le (by positivity) (by nlinarith [Real.sqrt_nonneg Λ]))
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨r, hr, hrone, hrnear, hrnear₂, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR (‖I‖ + 1) ε' (by positivity) hε'
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_fullspace_local_lower_jets k hα hα1.le hJ hε
  let D := (K + 1) * D₀ * (Q + 1) + D₁
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, d.norm_L, d.norm_inv, ?_⟩
  intro u hu F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  have hb := hestimate d.B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using d.small_B)
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) η hη hηc hηone
    (fun x => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    v hv
    F' H M hH hM (by
      intro x hx
      have hxR : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hηR hx
      exact hbound _ (hnear x hxR)) hh (by
      intro x hn
      have hxR : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval,
        heq _ (hnear x hxR)])
  have hsmall : ∀ x ∈ ball 0 (1/8), ∀ y ∈ ball 0 (1/8),
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    intro x hx y hy
    have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
    have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
    have hbxy := hb x y
    rw [hessian_radialCutoff_mul_eq v (by norm_num) x hxnorm,
      hessian_radialCutoff_mul_eq v (by norm_num) y hynorm] at hbxy
    simpa only [v, hT] using hbxy
  have hback := fullspace_hessian_holder_of_affine u (hu.of_le (by norm_num)) T x₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv hsmall
  have houterbound : ∀ z, |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z
    by_cases hz : z ∈ tsupport η
    · have hzR : ‖z‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hηR hz
      have hvb := hbound _ (hnear z hzR)
      rw [hT, abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 := by
        exact image_eq_zero_of_notMem_tsupport hz
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTinv x₀ u (hu.of_le (by norm_num)) H M hH hM houterbound
    (by simpa only [hT] using hh)
  constructor
  · intro x hx
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) := by
      apply (ball_subset_ball ?_) hx
      dsimp only [δ]
      gcongr
      norm_num
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx'
    have hmore : D₁ * M ≤ D * (‖F‖ + M) := by
      have hDlower : D₁ ≤ D := by
        have hbase : 0 ≤ (K + 1) * D₀ * (Q + 1) := by positivity
        dsimp only [D]
        linarith
      exact (mul_le_mul_of_nonneg_right hDlower hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  intro x hx y hy
  apply (hback x hx y hy).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  apply (schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn).trans
  dsimp only [D]
  nlinarith [norm_nonneg F]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1596

noncomputable section WrapFile0521
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fin_cases_one_f521 {d : ℕ} {α : Sort*} (a : α) (f : Fin (d + 1) → α) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  change Fin.cases a f (0 : Fin (d + 1)).succ = f 0
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalSpatialRealVector (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  WithLp.toLp 2 (fun i => y ((finSuccEquiv d).symm i, 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalToNullCurrentPoint_input_real (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z (0, 0) = 0) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1 =
      (0 : OAI.Analysis.Calculus.Current.Index d → ℝ) - nullSpatialShift (physicalSpatialRealVector d y) := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))).1 i = _
  rw [nullCoordinateProjection_real]
  cases i with
  | none =>
    simp [nullIndexEquiv_symm_none, nullRotation_action_time, physicalSpatialRealVector,
      nullSpatialShift, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection, OAI.Analysis.PDE.Green.spatialInjectionLinear, hz,
      fin_cases_one_f521, neg_div]
  | some i =>
    cases i with
    | none =>
      simp [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal, physicalSpatialRealVector,
        nullSpatialShift, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection, OAI.Analysis.PDE.Green.spatialInjectionLinear, hz,
        fin_cases_one_f521, neg_div]
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse, physicalSpatialRealVector,
        nullSpatialShift, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection, OAI.Analysis.PDE.Green.spatialInjectionLinear]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalToNullCurrentPoint_fiber_imaginary (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_input_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z (0, 0) = 0) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (0 - nullSpatialShift (physicalSpatialRealVector d y))
        (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y))) := by
  rw [physicalLatticeCurrent_time_entry, physicalToNullCurrentPoint_input_real d z hz,
    physicalToNullCurrentPoint_fiber_imaginary]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0521

noncomputable section WrapFile0522
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialPacketEmbedding (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 :=
  OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (fun i => y (finSuccEquiv d i)) q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPacketEmbedding_projection (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialPacketEmbedding d y q) = q :=
  OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding d _ q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPacketEmbedding_real (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    physicalSpatialRealVector d (spatialPacketEmbedding d y q) = y := by
  ext i
  simp [physicalSpatialRealVector, spatialPacketEmbedding, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPacketEmbedding_defining (d : ℕ) (a : ℝ) (τ : ℂ)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    spatialDefiningFunction d a τ (spatialPacketEmbedding d y q) =
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q := by
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d _) = _
  rw [spatialPacketEmbedding_projection]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_input_density_embedding {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z (0, 0) = 0) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    (physicalLatticeCurrent R h a κ cR cI v
      (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialPacketEmbedding d y q)) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (0 - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) q)) := by
  rw [physicalLatticeCurrent_input_density R h a κ cR cI v z hz,
    spatialPacketEmbedding_real, spatialPacketEmbedding_projection]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0522

noncomputable section WrapFile0523
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalNullTime (d : ℕ) (t : ℝ) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => t / Real.sqrt 2
  | some none => -t / Real.sqrt 2
  | some (some _) => 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fin_cases_one_output {d : ℕ} {α : Sort*} (a : α) (f : Fin (d + 1) → α) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalToNullCurrentPoint_output_real (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1 =
      physicalNullTime d (z (0, 0)) - nullSpatialShift (physicalSpatialRealVector d y) := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))).1 i = _
  rw [nullCoordinateProjection_real]
  cases i with
  | none =>
    simp [nullIndexEquiv_symm_none, nullRotation_action_time, physicalSpatialRealVector,
      nullSpatialShift, physicalNullTime, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection,
      OAI.Analysis.PDE.Green.spatialInjectionLinear, fin_cases_one_output]
    ring
  | some i =>
    cases i with
    | none =>
      simp [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal, physicalSpatialRealVector,
        nullSpatialShift, physicalNullTime, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection,
        OAI.Analysis.PDE.Green.spatialInjectionLinear, fin_cases_one_output]
      ring
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse, physicalSpatialRealVector,
        nullSpatialShift, physicalNullTime, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection,
        OAI.Analysis.PDE.Green.spatialInjectionLinear]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeCurrent_output_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (physicalNullTime d (z (0, 0)) - nullSpatialShift (physicalSpatialRealVector d y))
        (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y))) := by
  rw [physicalLatticeCurrent_time_entry, physicalToNullCurrentPoint_output_real,
    physicalToNullCurrentPoint_fiber_imaginary]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialRealVector_sub (d : ℕ) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialRealVector d (x - y) =
      physicalSpatialRealVector d x - physicalSpatialRealVector d y := by
  ext i
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialRealVector_norm_le (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    ‖physicalSpatialRealVector d x‖ ≤ ‖x‖ := by
  have hs : ‖physicalSpatialRealVector d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖x ((finSuccEquiv d).symm i, 0)‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2
    rw [(finSuccEquiv d).symm.sum_comp (fun i => ‖x (i, 0)‖ ^ 2), Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x (i, j)‖) (Finset.mem_univ (0 : Fin 3))
  nlinarith [norm_nonneg (physicalSpatialRealVector d x), norm_nonneg x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialRealVector_distance (d : ℕ) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    ‖physicalSpatialRealVector d x - physicalSpatialRealVector d y‖ ≤ ‖x - y‖ := by
  rw [← physicalSpatialRealVector_sub]
  exact physicalSpatialRealVector_norm_le d (x - y)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0523

noncomputable section WrapFile0788
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_full_ball_geometry (d : ℕ) :
    ∃ L₀ : ℝ, 10000 ≤ L₀ ∧ ∀ (h L : ℝ) (τ : ℂ), 0 < h → L₀ ≤ L →
      h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (u : Option (Fin d) → ℂ),
      u ∈ outputParameterPatch d (Real.sqrt L)⁻¹ →
      ∀ x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3,
      ‖x - spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u)‖ ≤ h →
      spatialDefiningFunction d (h * L) τ x < 0 ∧
      OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) none ≠ 0 ∧
      ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) / (h * L : ℝ)‖ ≤ 1 / 100 ∧
      ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x))‖ ≤ 2 * (Real.sqrt L)⁻¹ := by
  obtain ⟨δ, C, hδ, hC, hlip⟩ := physical_coordinates_lipschitz d
  let D : ℝ := ‖OAI.Analysis.PDE.Green.physicalSpatialProjection d‖ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨L₀, hL₀, hth⟩ := output_log_threshold d hδ hC hD
  refine ⟨L₀, hL₀, ?_⟩
  intro h L τ hh hL ht ht' y u hu x hx
  obtain ⟨hL0, hγ1, hDδ, hCD⟩ := hth L hL
  have ha : 0 < h * L := mul_pos hh hL0
  have hγ : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg L)
  have hup : u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d := OAI.Analysis.PDE.Green.openFiberParameterBall_subset d
    (outputParameterPatch_subset hγ hγ1 hu)
  let center := spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u)
  have hq : ‖OAI.Analysis.PDE.Green.physicalSpatialProjection d x - OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u‖ ≤ D * h := by
    have he := (OAI.Analysis.PDE.Green.physicalSpatialProjection d).le_opNorm (x - center)
    rw [map_sub, spatialPacketEmbedding_projection] at he
    have hmul := mul_le_mul_of_nonneg_left hx (norm_nonneg (OAI.Analysis.PDE.Green.physicalSpatialProjection d))
    apply (he.trans hmul).trans
    dsimp only [D]
    nlinarith
  have hqδ : ‖OAI.Analysis.PDE.Green.physicalSpatialProjection d x - OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u‖ ≤ h * L * δ :=
    hq.trans (by nlinarith)
  have hcoord := hlip (h * L) τ u (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ha ht ht' hup hqδ
  have hdiff : ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates (h * L) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) - u‖ ≤
      (Real.sqrt L)⁻¹ / (4 * ((d : ℝ) + 1)) := by
    apply hcoord.2.trans
    calc
      _ ≤ (C / (h * L)) * (D * h) :=
        mul_le_mul_of_nonneg_left hq (div_nonneg hC.le ha.le)
      _ = C * D / L := by field_simp
      _ ≤ _ := hCD
  have hs := outputParameterPatch_stable hγ hγ1 hu hdiff
  refine ⟨?_, hcoord.1, hs.1, ?_⟩
  · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0
    rw [OAI.Analysis.PDE.Green.physical_defining_coordinates]
    have hp := hs.2.2
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates (h * L) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) i‖ ^ 2) <
      (1 / 100 : ℝ) at hp
    linarith
  · have he : ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x))‖ ^ 2 =
        ∑ i, ‖OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have ht := hs.2.1
    change (∑ i, ‖OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) i‖ ^ 2) ≤
      4 * (Real.sqrt L)⁻¹ ^ 2 at ht
    nlinarith [norm_nonneg (transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)))]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0788

noncomputable section WrapFile0794
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_background_trace_upper (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    (∑ i, (spatialBackgroundMatrix d τ q i i).re) ≤ 3 := by
  have he := (finSuccEquiv d).sum_comp (fun i => (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q i i).re)
  simpa only [spatialBackgroundMatrix, Matrix.submatrix_apply, he] using
    (OAI.Analysis.Calculus.Current.physicalBackgroundHessian_trace_bounds a τ q hY hr).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_ball_energy_lower (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h a : ℝ), 0 < h → 0 < a → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ∀ (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (lam m : ℝ), 0 < lam → 0 ≤ m → m ≤ lam ^ (n + 1) →
      Metric.closedBall x₀ h ⊆
        {y | spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ),
      ContDiffOn ℝ 2 u (Metric.ball x₀ h) → ContinuousOn u (Metric.closedBall x₀ h) →
      (∀ x ∈ Metric.closedBall x₀ h, u x ≤ 0) →
      (∀ x ∈ Metric.ball x₀ h, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y + u y) x)).PosSemidef) →
      (∀ x ∈ Metric.ball x₀ h, OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y + u y) x) =
        lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      (∀ x ∈ Metric.ball x₀ h,
        m ≤ (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      c * h ^ 2 * m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        (-u x₀) * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x₀) 0 0).re := by
  obtain ⟨c, hc, hb⟩ := exists_ball_energy_lower n (C := 3) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro R h a hh ha ι _ κ cR cI v z ht x₀ lam m hlam hm hml hball u hu huc hu0 hPSD hPDE hμ
  let B := fun y => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y
  let μ := fun y => (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ Metric.closedBall x₀ h) :
      OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime z) :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
      ((show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from hball hx).le.trans (by norm_num))
  have hBa (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ Metric.closedBall x₀ h) :
      ContDiffAt ℝ 2 B x := contDiffAt_const.mul
        (spatial_functions_contDiffAt (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x (hreg x hx)).2
  apply hb x₀ h lam m hh hlam hm hml B u μ
    (fun x hx => (hBa x (Metric.ball_subset_closedBall hx)).contDiffWithinAt) hu
    (fun x hx => (hBa x hx).continuousAt.continuousWithinAt) huc
  · intro x hx
    apply OAI.Analysis.PDE.Dirichlet.complexify_posDef_of_posSemidef_mooreDet_pos _ (hPSD x hx)
    rw [hPDE x hx]
    apply mul_pos hlam
    apply physicalLatticeCurrent_time_pos R h a hh ha.ne' κ cR cI v
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact (hreg x (Metric.ball_subset_closedBall hx)).1
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from
        hball (Metric.ball_subset_closedBall hx)).le
  · intro x hx
    have hr := hreg x (Metric.ball_subset_closedBall hx)
    obtain ⟨w, hw⟩ := spatial_background_outer (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z)
      (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) hr.1
    refine ⟨w, ?_, ?_⟩
    · have hs := (spatial_functions_contDiffAt (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x hr).2
      have he := quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots
        (f := fun _ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => (0 : ℝ)) contDiffAt_const hs 0 lam
      simp only [zero_mul, zero_add, zero_smul] at he
      change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * spatialBackgroundFunction (n + 1)
        (OAI.Analysis.PDE.Green.energyComplexTime z) y) x = _
      rw [he, quaternionHessian_spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) x hr.1, hw]
    · rw [← hw]
      exact spatial_background_trace_upper (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) _ hr.1
        (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 from
          (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from
            hball (Metric.ball_subset_closedBall hx)).le)
  · exact hPDE
  · exact hμ
  · intro x hx
    exact hu0 x (by simpa only [Metric.mem_closedBall, dist_eq_norm, hx] using (le_refl h))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0794

noncomputable section WrapFile0524
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseArgument_physicalNullTime {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (v : Fin d → ℝ) (t : ℝ) :
    OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (physicalNullTime d t) =
      -t * ‖packetSpatialFrequency κ v‖ := by
  rw [norm_packetSpatialFrequency hκ]
  simp only [OAI.Analysis.Calculus.Current.phaseArgument, OAI.Analysis.Calculus.Current.modeCovector, Fintype.sum_option, OAI.Analysis.Calculus.Current.realPhaseRow, physicalNullTime,
    mul_zero, Finset.sum_const_zero, add_zero]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem planeWave_packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    planeWave (packetCycleFrequency κ v) y =
      Complex.exp ((inner ℝ y (packetSpatialFrequency κ v) : ℝ) * Complex.I) := by
  unfold planeWave packetCycleFrequency
  rw [inner_smul_right]
  congr 2
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetBaseWave_eq_halfWave_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) (t : ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ cR cI v (physicalNullTime d t) y =
      ∑ i, (cR i + cI i * Complex.I) *
        Complex.exp (-Complex.I * ((t * ‖packetSpatialFrequency (κ i) (v i)‖ : ℝ) : ℂ)) *
        Complex.exp ((inner ℝ y (packetSpatialFrequency (κ i) (v i)) : ℝ) * Complex.I) := by
  unfold packetBaseWave finiteWave
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [phaseComplex_eq_exp, phaseArgument_physicalNullTime (hκ i), planeWave_packetCycleFrequency]
  congr 2
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_packetBaseWave_time_space {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) :
    ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      packetBaseWave κ cR cI v (physicalNullTime d p.1) p.2) := by
  simp_rw [packetBaseWave_eq_halfWave_sum κ cR cI v hκ]
  apply ContDiff.sum
  intro i hi
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ((p.1 * ‖packetSpatialFrequency (κ i) (v i)‖ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ((inner ℝ p.2 (packetSpatialFrequency (κ i) (v i)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)
  exact (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul h1))).mul
    (Complex.contDiff_exp.comp (h2.mul contDiff_const))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0524

noncomputable section WrapFile0525
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (s : ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y =
      (s : ℂ) * packetBaseWave κ cR cI v x y := by
  simp only [packetBaseWave, finiteWave, phaseComplex_eq_exp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y‖ =
      s * ‖packetBaseWave κ cR cI v x y‖ := by
  rw [packetBaseWave_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetSupNorm {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) : ℝ :=
  sSup (Set.range (fun y => ‖packetBaseWave κ cR cI v 0 y‖))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bddAbove_packet_norm {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    BddAbove (Set.range (fun y => ‖packetBaseWave κ cR cI v 0 y‖)) := by
  refine ⟨∑ i, ‖OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) 0‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact norm_finiteWave_le _ _ y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_packet_le_sup {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ cR cI v 0 y‖ ≤ packetSupNorm κ cR cI v :=
  le_csSup (bddAbove_packet_norm κ cR cI v) (Set.mem_range_self y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetSupNorm_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    0 ≤ packetSupNorm κ cR cI v :=
  (norm_nonneg _).trans (norm_packet_le_sup κ cR cI v 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_packet_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hP : 0 < packetSupNorm κ cR cI v) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
      (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v 0 y‖ ≤ 1 := by
  rw [norm_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)]
  calc
    _ ≤ (packetSupNorm κ cR cI v)⁻¹ * packetSupNorm κ cR cI v :=
      mul_le_mul_of_nonneg_left (norm_packet_le_sup κ cR cI v y) (inv_nonneg.mpr hP.le)
    _ = 1 := inv_mul_cancel₀ hP.ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_packet_near_sup {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hP : 0 < packetSupNorm κ cR cI v) {b : ℝ} (hb : b < 1) :
    ∃ y, b < ‖packetBaseWave κ (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
      (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v 0 y‖ ^ 2 := by
  by_cases hb0 : b < 0
  · exact ⟨0, hb0.trans_le (sq_nonneg _)⟩
  have hb0' : 0 ≤ b := le_of_not_gt hb0
  have hs : Real.sqrt b < 1 := by
    simpa using Real.sqrt_lt_sqrt hb0' hb
  have hlt : Real.sqrt b * packetSupNorm κ cR cI v < packetSupNorm κ cR cI v := by
    nlinarith
  obtain ⟨z, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty
    (fun y => ‖packetBaseWave κ cR cI v 0 y‖)) hlt
  refine ⟨y, ?_⟩
  rw [norm_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)]
  have hdiv : Real.sqrt b < (packetSupNorm κ cR cI v)⁻¹ * ‖packetBaseWave κ cR cI v 0 y‖ := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (lt_div_iff₀ hP).mpr hy
  nlinarith [Real.sq_sqrt hb0', Real.sqrt_nonneg b]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_rpow_packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (q : ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (μ : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)) :
    (∫ y, ‖packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y‖ ^ q ∂μ) =
      s ^ q * ∫ y, ‖packetBaseWave κ cR cI v x y‖ ^ q ∂μ := by
  simp_rw [norm_packetBaseWave_scale κ cR cI v hs,
    Real.mul_rpow hs (norm_nonneg _)]
  exact integral_const_mul _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sq_packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (μ : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)) :
    (∫ y, ‖packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y‖ ^ 2 ∂μ) =
      s ^ 2 * ∫ y, ‖packetBaseWave κ cR cI v x y‖ ^ 2 ∂μ := by
  simp_rw [norm_packetBaseWave_scale κ cR cI v hs, mul_pow]
  exact integral_const_mul _ _

end OAI.Analysis.PDE.Concentration
end
end WrapFile0525

noncomputable section WrapFile0526
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance torusPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance torusPacketCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance torusPacketCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def torusPacket {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : C(UnitAddTorus (Option (Fin d)), ℂ) :=
  torusIndexedWave m (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetBaseWave_spatialCoordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : Option (Fin d) → ℝ) :
    packetBaseWave κ cR cI v x ((100 : ℝ) • R (spatialFromCoordinates y)) =
      torusPacket κ cR cI v m x (fun i => (y i : UnitAddCircle)) :=
  finiteWave_spatialCoordinates R _ m _
    (fun j => packetCycleFrequency_basis R (κ j) (v j) (m j) (hm j)) y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_packetBaseWave_eq_torus {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (F : ℂ → ℝ) :
    (∫ y in physicalSpatialCell R, F (packetBaseWave κ cR cI v x y)) =
      |LinearMap.det (spatialCellMap R).toLinearMap| *
        ∫ z, F (torusPacket κ cR cI v m x z) := by
  rw [integral_physicalSpatialCell,
    UnitAddTorus.integral_preimage (fun z => F (torusPacket κ cR cI v m x z)) (fun _ => 0)]
  simp only [zero_add]
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  intro y hy
  dsimp only
  rw [packetBaseWave_spatialCoordinates R κ cR cI v m hm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_spatial_range_eq_torus_range {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    Set.range (packetBaseWave κ cR cI v x) = Set.range (torusPacket κ cR cI v m x) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    let u : Option (Fin d) → ℝ := ((100 : ℝ)⁻¹ • R.symm y).ofLp
    refine ⟨fun i => (u i : UnitAddCircle), ?_⟩
    rw [← packetBaseWave_spatialCoordinates R κ cR cI v m hm]
    have hu : spatialFromCoordinates u = (100 : ℝ)⁻¹ • R.symm y := rfl
    rw [hu, map_smul, R.apply_symm_apply, smul_smul]
    norm_num
  · rintro ⟨z, rfl⟩
    choose y hy using fun i => Quotient.exists_rep (z i)
    refine ⟨(100 : ℝ) • R (spatialFromCoordinates y), ?_⟩
    rw [packetBaseWave_spatialCoordinates R κ cR cI v m hm]
    congr 1
    funext i
    exact hy i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetSupNorm_eq_torus_norm {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) :
    packetSupNorm κ cR cI v = ‖torusPacket κ cR cI v m 0‖ := by
  have hr := packet_spatial_range_eq_torus_range R κ cR cI v m hm 0
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro b ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hr.subset (Set.mem_range_self y)
    dsimp only
    rw [← hz]
    exact ContinuousMap.norm_coe_le_norm _ _
  · apply (ContinuousMap.norm_le _ (packetSupNorm_nonneg κ cR cI v)).mpr
    intro z
    obtain ⟨y, hy⟩ := hr.symm.subset (Set.mem_range_self z)
    rw [← hy]
    exact norm_packet_le_sup κ cR cI v y

end OAI.Analysis.PDE.Concentration
end
end WrapFile0526

noncomputable section WrapFile1598
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_affine_mapsTo_ball (L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (x₀ : (EuclideanSpace ℝ (Fin m)))
    {r P ρ : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) (hL : ‖L‖ ≤ P)
    (hscale : 2*r*P < ρ) :
    MapsTo (fun z ↦ x₀+L (r • z)) (closedBall 0 2) (ball x₀ ρ) := by
  intro z hz
  have hz' : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  calc
    _ ≤ ‖L‖*‖r • z‖ := L.le_opNorm _
    _ = ‖L‖*(r*‖z‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    _ ≤ P*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hz' hr)
      (mul_nonneg hr (norm_nonneg _)) hP
    _ = 2*r*P := by ring
    _ < ρ := hscale

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_radial_cutoff_jet_bound
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v (closedBall 0 2) α N →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x y,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let η : (EuclideanSpace ℝ (Fin m)) → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1/2)
  have hη : ContDiff ℝ 3 η := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by simp)
  have hs : tsupport η ⊆ closedBall (0:(EuclideanSpace ℝ (Fin m))) 1 := by
    have hh : tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (1/2) : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      OAI.Analysis.PDE.Schauder.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη (isCompact_closedBall 0 2) hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0:(EuclideanSpace ℝ (Fin m))) 1) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2
    · exact hFn x hx
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F univ 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) (fun x _ ↦ hFnT x)
    (fun x hx y hy ↦ hFh x hx.2 y hy.2)
  constructor
  · intro x
    exact (hFnT x).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x y
    have hh := hFhT x (mem_univ _) y (mem_univ _)
    norm_num only [show (2:ℝ)-1=1 by norm_num,Real.one_rpow,div_one] at hh
    exact hh.trans_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_affine_cutoff_hessian_bound
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m))), ‖A‖ ≤ P →
      MapsTo (fun z ↦ b+A z) (closedBall 0 2) Kset →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) x‖ ≤ C*‖U‖) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨D,hD,hcut⟩ := exists_radial_cutoff_jet_bound (m := m) hα hα1
  have hQ : 0 < affineJetConstant P α := (affineJetConstant_bounds hP).1
  refine ⟨D*(6*affineJetConstant P α),by positivity,?_⟩
  intro A b hA himage u hu U hU0 hU1 hU2
  have hjet := stored_jet_affine_uniform hα hα1 hP u hu U hU0 hU1 hU2 A b hA himage
  have hh := hcut (fun z ↦ u (b+A z)) (hu.comp (contDiff_const.add A.contDiff))
    (6*(affineJetConstant P α*‖U‖)) (by positivity) hjet
  simpa only [mul_assoc] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_interior_normalized_cutoff_hessian_bound
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (x₀ : (EuclideanSpace ℝ (Fin m))) (r : ℝ),
      ‖L‖ ≤ P → 0 < r → r ≤ 1 →
      MapsTo (fun z ↦ x₀+L (r • z)) (closedBall 0 2) Kset →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) x‖ ≤ C*‖U‖) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_affine_cutoff_hessian_bound
    (hΩK := hΩK) hα hα1 hP
  refine ⟨C,hC,?_⟩
  intro L x₀ r hL hr hr1 himage
  have hn : ‖r • L‖ ≤ P := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hL hr.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hP)
  have hm : MapsTo (fun z ↦ x₀+(r • L) z) (closedBall 0 2) Kset := by
    simpa only [smul_apply,map_smul] using himage
  simpa only [smul_apply,map_smul] using hbound (r • L) x₀ hn hm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1598

noncomputable section WrapFile1599
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorPointwiseFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorPointwiseFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorPointwiseSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorPointwiseSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_pointwise_schauder (hm : 3 ≤ m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ K} {α ell Λ N ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ)
    (x₀ : (EuclideanSpace ℝ (Fin m))) (hball : closedBall x₀ ρ ⊆ K) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)),
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N*‖x-y‖^α) →
      (∀ z, ell*‖z‖^2 ≤ inner ℝ z (A x₀ z)) →
      (∀ z, inner ℝ z (A x₀ z) ≤ Λ*‖z‖^2) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → ∀ F : (EuclideanSpace ℝ (Fin m)) → ℝ,
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ B M, 0 ≤ B → 0 ≤ M →
      (∀ x ∈ K, ‖u x‖ ≤ M) →
      (∀ x ∈ K, ‖F x‖ ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, ‖F x-F y‖ ≤ B*‖x-y‖^α) →
      (∀ x ∈ K, OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      (∀ x ∈ closedBall x₀ δ,
        ‖u x‖ ≤ ε*‖U‖+D*(B+M) ∧
        ‖fderiv ℝ u x‖ ≤ ε*‖U‖+D*(B+M) ∧
        ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*‖U‖+D*(B+M)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε*‖U‖+D*(B+M))*‖x-y‖^α) := by
  let k : Fin m := ⟨0, by omega⟩
  obtain ⟨C, hC, hcut⟩ := exists_uniform_interior_normalized_cutoff_hessian_bound
    (hΩK := hΩK) hα.le hα1.le (Real.sqrt_nonneg Λ)
  obtain ⟨r, hr, hrone, hrnear, hrnear₂, δ, hδ, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_interior_local_jet_schauder hm k hα hα1 hell hΛ hN hρ
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro ε hε
  let ε' := ε/(C+1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε' hε'
  let D := D₀+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAs hAn hAh hlower hupper u hu F U hU₀ hU₁ hU₂ B M hB hM hub hFn hFh heq
  have h₀K : x₀ ∈ K := hball (mem_closedBall_self hρ.le)
  obtain ⟨A', hA', hA'n⟩ := exists_closedBall_matrix_field x₀ hρ.le hα hN A
    (fun x hx => hAn x (hball hx))
    (fun x hx y hy => hAh x (hball hx) y (hball hy))
  have hpd : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' x₀).PosDef := by
    rw [hA' x₀ (mem_closedBall_self hρ.le)]
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ (hAs _ h₀K)
    intro z hz
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hell (sq_pos_of_pos (norm_pos_iff.mpr hz))) (hlower z)
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' x₀) = A x₀ := by
    rw [hA' x₀ (mem_closedBall_self hρ.le)]
    exact OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ (hAs _ h₀K)
  obtain ⟨L, hL, hLi, hLestimate⟩ := hestimate A' hA'n x₀ hpd
    (by simpa only [hclm] using hlower) (by simpa only [hclm] using hupper)
  obtain ⟨F', hF', hF'n⟩ := exists_closedBall_holder_field x₀ hρ.le hα hB F
    (fun x hx => hFn x (hball hx))
    (fun x hx y hy => hFh x (hball hx) y (hball hy))
  have hscale : 2*r*Real.sqrt Λ < ρ := by
    have hh := (lt_div_iff₀ (by positivity)).mp hrnear₂
    nlinarith
  have himage : MapsTo (fun z => x₀+L (r • z)) (closedBall 0 2) K :=
    (normalized_affine_mapsTo_ball L.toContinuousLinearMap x₀ hr.le
      (Real.sqrt_nonneg Λ) hL hscale).mono_right (ball_subset_closedBall.trans hball)
  have houter := (hcut L.toContinuousLinearMap x₀ r hL hr hrone himage
    u (hu.of_le (by norm_num)) U hU₀ hU₁ hU₂).2
  have hactual (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball x₀ ρ) :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    have hxclosed := ball_subset_closedBall hx
    have hxK := hball hxclosed
    rw [hF' x hxclosed]
    have hm : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') u x =
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun y => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A y)) u x := by
      apply OAI.Analysis.PDE.Schauder.nondivergenceOperator_congr_at
      exact hA' x hxclosed
    rw [hm, ← OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator A u (hu.of_le (by norm_num)) x (hAs _ hxK)]
    exact heq x hxK
  obtain ⟨hjets, hholder⟩ := hLestimate u hu F' (C*‖U‖) M (by positivity) hM
    (fun x hx => by simpa only [Real.norm_eq_abs] using hub x (hball (ball_subset_closedBall hx)))
    hactual houter
  have hbudget : ε'*(C*‖U‖)+D₀*(‖F'‖+M) ≤ ε*‖U‖+D*(B+M) := by
    have hs : ε'*C ≤ ε := by
      dsimp only [ε']
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have herr := mul_le_mul_of_nonneg_right hs (norm_nonneg U)
    have hforce : D₀*(‖F'‖+M) ≤ D*(B+M) := by
      have hD₀D : D₀ ≤ D := by dsimp only [D]; linarith
      exact mul_le_mul hD₀D (by linarith) (by positivity) hD.le
    nlinarith
  have hvalue : M ≤ ε*‖U‖+D*(B+M) := by
    have hD1 : 1 ≤ D := by dsimp only [D]; linarith
    have hb := mul_le_mul_of_nonneg_right hD1 (add_nonneg hB hM)
    nlinarith [mul_nonneg hε.le (norm_nonneg U)]
  have hsmall (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ closedBall x₀ (δ/2)) : x ∈ ball x₀ δ :=
    lt_of_le_of_lt hx (half_lt_self hδ)
  constructor
  · intro x hx
    obtain ⟨h₀,h₁,h₂⟩ := hjets x (hsmall x hx)
    exact ⟨(by simpa only [Real.norm_eq_abs] using h₀.trans hvalue), h₁.trans hbudget, h₂.trans hbudget⟩
  · intro x hx y hy
    exact (hholder x (hsmall x hx) y (hsmall y hy)).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1599

noncomputable section WrapFile1600
open Set Metric InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdPointwiseFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdPointwiseFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdPointwiseSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdPointwiseSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdPointwiseThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdPointwiseThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_third_pointwise_schauder (hm : 3 ≤ m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α ell Λ N ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ)
    (x₀ : (EuclideanSpace ℝ (Fin m))) (hball : closedBall x₀ ρ ⊆ K) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)),
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N*‖x-y‖^α) →
      (∀ z, ell*‖z‖^2 ≤ inner ℝ z (A x₀ z)) →
      (∀ z, inner ℝ z (A x₀ z) ≤ Λ*‖z‖^2) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 u → ∀ F : Fin m → (EuclideanSpace ℝ (Fin m)) → ℝ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∀ B Q, 0 ≤ B → 0 ≤ Q →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ Q) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Q) →
      (∀ j x, x ∈ K → ‖F j x‖ ≤ B) →
      (∀ j x, x ∈ K → ∀ y ∈ K, ‖F j x-F j y‖ ≤ B*‖x-y‖^α) →
      (∀ j x, x ∈ K → OAI.Analysis.PDE.Elliptic.ellipticTrace A
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.basisFun (Fin m) ℝ j)) x = F j x) →
      (∀ x ∈ closedBall x₀ δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+Q)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+Q))*‖x-y‖^α) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  obtain ⟨δ,hδ,hlocal⟩ := OAI.Analysis.PDE.Dirichlet.interior_pointwise_schauder (hΩK := hΩK)
    hm hα hα1 hell hΛ hN hρ x₀ hball
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  let ε' := ε/((m:ℝ)+1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀,hD₀,hest⟩ := hlocal ε' hε'
  let D := (m:ℝ)*(D₀+ε')+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro A hAs hAn hAh hlower hupper u hu F T hT B Q hB hQ hDu hD₂u hFn hFh heq
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hdir (j : Fin m) := exists_directional_C2Holder hΩ hΩK hα.le hQ u hu3 T hT hDu hD₂u
    (b j) (by simpa only [b.norm_eq_one] using (le_refl (1:ℝ)))
  choose U hUn hU₀ hU₁ hU₂ using hdir
  have hc j := hest A hAs hAn hAh hlower hupper
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b j)) (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (b j))
    (F j) (U j) (hU₀ j) (hU₁ j) (hU₂ j) B Q hB hQ (by
      intro x hx
      exact ((fderiv ℝ u x).le_opNorm (b j)).trans
        (by simpa only [b.norm_eq_one,mul_one] using hDu x hx)) (hFn j) (hFh j) (heq j)
  have hcb j : ε'*‖U j‖+D₀*(B+Q) ≤ ε'*(Q+‖T‖)+D₀*(B+Q) := by
    exact add_le_add (mul_le_mul_of_nonneg_left (hUn j) hε'.le) le_rfl
  have hbudget : (m:ℝ)*(ε'*(Q+‖T‖)+D₀*(B+Q)) ≤ ε*‖T‖+D*(B+Q) := by
    have he : (m:ℝ)*ε' ≤ ε := by
      dsimp only [ε']
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have ht : (m:ℝ)*ε'*‖T‖ ≤ ε*‖T‖ := mul_le_mul_of_nonneg_right he (norm_nonneg T)
    have hb : 0 ≤ (m:ℝ)*ε'*B := by positivity
    dsimp only [D]
    have hident : ε*‖T‖+((m:ℝ)*(D₀+ε')+1)*(B+Q) - (m:ℝ)*(ε'*(Q+‖T‖)+D₀*(B+Q)) =
        (ε*‖T‖ - (m:ℝ)*ε'*‖T‖) + (m:ℝ)*ε'*B + B + Q := by ring
    linarith only [hident, ht, hb, hB, hQ]
  constructor
  · intro x hx
    have ht := third_norm_le_of_directional_hessians b u hu3 x
      (ε'*(Q+‖T‖)+D₀*(B+Q)) (fun j => ((hc j).1 x hx).2.2.trans (hcb j))
    have ht' : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤
        (m:ℝ)*(ε'*(Q+‖T‖)+D₀*(B+Q)) := by
      simpa only [Fintype.card_fin] using ht
    exact ht'.trans hbudget
  · intro x hx y hy
    have ht := third_difference_le_of_directional_hessians b u hu3 x y
      ((ε'*(Q+‖T‖)+D₀*(B+Q))*‖x-y‖^α) (by
        intro j
        exact ((hc j).2 x hx y hy).trans
          (mul_le_mul_of_nonneg_right (hcb j) (Real.rpow_nonneg (norm_nonneg _) _)))
    have ht' : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        ((m:ℝ)*(ε'*(Q+‖T‖)+D₀*(B+Q)))*‖x-y‖^α := by
      simpa only [Fintype.card_fin,mul_assoc] using ht
    exact ht'.trans (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1600

noncomputable section WrapFile1601
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {m n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreThirdFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreThirdFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreThirdSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreThirdSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreThirdThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreThirdThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreOriginalFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreOriginalFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreOriginalSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreOriginalSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stored_pullback_first_second_bound (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    {Γ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΓK : Γ ⊆ K} {α R : ℝ}
    (u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hu : ContDiff ℝ 2 u) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΓK α) (hUn : ‖U‖ ≤ R)
    (hU₁ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU₂ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    (∀ x ∈ e ⁻¹' K, ‖fderiv ℝ (u ∘ e) x‖ ≤ R) ∧
    (∀ x ∈ e ⁻¹' K, ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ R) := by
  constructor
  · intro x hx
    apply (OAI.Analysis.PDE.Dirichlet.norm_fderiv_isometry_comp_le e u (hu.differentiable (by norm_num)) x).trans
    rw [← hU₁ ⟨e x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U).trans hUn)
  · intro x hx
    apply (OAI.Analysis.PDE.Dirichlet.norm_second_isometry_comp_le e u hu x).trans
    rw [← hU₂ ⟨e x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le U.val.2.2 _).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hUn)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_interior_third_pointwise_schauder (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) {Γ K O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΓK : Γ ⊆ K}
    (hO : IsOpen O) (hKO : K ⊆ O) {α ell Λ R ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (x₀ : (EuclideanSpace ℝ (Fin m))) (hball : closedBall x₀ ρ ⊆ e ⁻¹' K) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ), ContDiff ℝ 4 u → DifferentiableOn ℝ f O →
      (∀ x ∈ O, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΓK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ell*‖z‖^2 ≤ inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e x₀)) z)) →
      (∀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), inner ℝ z (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e x₀)) z) ≤ Λ*‖z‖^2) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' K) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x) →
      ∀ B, 0 ≤ B → (∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*dist x y^α) →
      (∀ x ∈ closedBall x₀ δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ ε*‖T‖+D*(B+R)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤
          (ε*‖T‖+D*(B+R))*‖x-y‖^α) := by
  obtain ⟨N,hN,hcoefficient⟩ := exists_actual_moore_coefficient_bound (hΩK := hΓK) hα.le hR
  obtain ⟨δ,hδ,hlocal⟩ := interior_third_pointwise_schauder hm isOpen_empty
    (empty_subset (e ⁻¹' K)) hα hα1 hell hΛ hN hρ x₀ hball
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hestimate⟩ := hlocal ε hε
  refine ⟨D,hD,?_⟩
  intro u f hu hf heq U hUn hU₁ hU₂ hlower hupper T hT B hB hfn hfh
  let A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun y =>
    OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e y)))
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let F : Fin m → (EuclideanSpace ℝ (Fin m)) → ℝ := fun j y => OAI.Analysis.PDE.Dirichlet.directionalDerivative f (e (b j)) (e y)
  obtain ⟨hAn,hAh⟩ := hcoefficient u U hUn hU₂
  have hAs x : (A x).toLinearMap.IsSymmetric :=
    OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ (OAI.Analysis.PDE.Dirichlet.detRealOperator_isSymmetric _)
  have hAn' x (hx : x ∈ e ⁻¹' K) : ‖A x‖ ≤ N := by
    simpa only [A,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hAn (e x) hx
  have hAh' x (hx : x ∈ e ⁻¹' K) y (hy : y ∈ e ⁻¹' K) :
      ‖A x-A y‖ ≤ N*‖x-y‖^α := by
    simpa only [A,dist_eq_norm] using OAI.Analysis.PDE.Dirichlet.isometryConjugate_holder e
      (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) hAh hx hy
  have hAl z : ell*‖z‖^2 ≤ inner ℝ z (A x₀ z) := by
    dsimp only [A]
    rw [real_inner_comm, OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate, real_inner_comm]
    simpa only [e.norm_map] using hlower (e z)
  have hAu z : inner ℝ z (A x₀ z) ≤ Λ*‖z‖^2 := by
    dsimp only [A]
    rw [real_inner_comm, OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate, real_inner_comm]
    simpa only [e.norm_map] using hupper (e z)
  obtain ⟨hDu,hD₂u⟩ := stored_pullback_first_second_bound e u (hu.of_le (by norm_num)) U hUn hU₁ hU₂
  apply hestimate A (fun x _ => hAs x) hAn' hAh' hAl hAu (u ∘ e) (hu.comp e.contDiff)
    F T hT B R hB hR hDu hD₂u
  · intro j x hx
    have hv : ‖e (b j)‖ = 1 := by rw [e.norm_map,b.norm_eq_one]
    exact ((fderiv ℝ f (e x)).le_opNorm (e (b j))).trans
      (by simpa only [hv,mul_one] using hfn (e x) hx)
  · intro j x hx y hy
    have hv : ‖e (b j)‖ = 1 := by rw [e.norm_map,b.norm_eq_one]
    have hb := (fderiv ℝ f (e x)-fderiv ℝ f (e y)).le_opNorm (e (b j))
    have hnorm := hfh (e x) hx (e y) hy
    have hb' : ‖F j x-F j y‖ ≤ ‖fderiv ℝ f (e x)-fderiv ℝ f (e y)‖ := by
      simpa only [F,OAI.Analysis.PDE.Dirichlet.directionalDerivative,sub_apply,hv,mul_one] using hb
    exact hb'.trans (by simpa only [e.isometry.dist_eq,dist_eq_norm] using hnorm)
  · intro j x hx
    exact moore_directional_equation_isometry_on_open e u f (hu.of_le (by norm_num))
      hO hf heq x (b j) (hKO hx)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1601

noncomputable section WrapFile1512
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_local_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_radial_schauder_with_drift hm k hα hα1
  let ρ' := min 1 (ρ / (Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let Nb' := r^2 * J * Q * Nb
  have hNb' : 0 ≤ Nb' := by dsimp only [Nb']; positivity
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (‖I‖ + 1) Nb' ε' (by positivity) hNb' hε'
  let D := (K + 1) * D₀ * (Q + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, ⟨d.c, d.c_pos, d.normal⟩, d.norm_L, d.norm_inv, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hcoord (x : E) : (x₀ + d.L (r • x)) k = (r*d.c)*x k :=
    scaled_boundary_affine_coordinate k d.L x₀ hx₀ d.normal x
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  let b' := affineDriftHolder hα.le b x₀ T (r^2)
  have hbn' : ‖b'‖ ≤ Nb' :=
    norm_scaled_affine_drift_le hα.le (Real.sqrt_nonneg Λ) hJ hNb
      b hbn x₀ T hTnorm hTinv
  have hb := hestimate d.B d.small_B
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) b' hbn'
    v hv (by
      intro x hxR hx
      exact hz _ (hnear x hxR) (by rw [hcoord, hx, mul_zero]))
    F' H M hH hM (by
      intro x hxR hxk
      exact hbound _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hxk)) hh (by
      intro x hxR hx
      have hbval := affineDriftHolder_derivative hα.le b u (hu.differentiable (by norm_num)) x₀ T (r^2) x
      have hbval' : fderiv ℝ v x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b' x) =
          r^2 * fderiv ℝ u (x₀ + d.L (r • x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + d.L (r • x))) := by
        simpa only [v, b', hT] using hbval
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval, hbval',
        heq _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hx)]
      ring)
  have hsmall : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    simpa only [v, hT] using hb
  have hback := halfspace_hessian_holder_of_affine k u (hu.of_le (by norm_num)) T x₀ hx₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv (mul_pos hr d.c_pos) (by
      intro x
      rw [hT, d.normal]
      change d.c * (r * x k) = (r * d.c) * x k
      ring) hsmall
  intro x hx hxk y hy hyk
  apply (hback x hx hxk y hy hyk).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  exact schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn

end OAI.Analysis.PDE.Schauder
end
end WrapFile1512

noncomputable section WrapFile1514
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_local_jet_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_local_schauder_with_drift hm k hα hα1 hell hΛ hN hNb hρ
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let δ' := min δ ((1/4)/(J+1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos (by norm_num) (by positivity))
  refine ⟨r, hr, hrone, hrnear, δ', hδ', ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε hε
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_halfspace_local_lower_jets k hα hα1.le hJ hε
  let D := D₀ + D₁ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD₀D : D₀ ≤ D := by dsimp only [D]; linarith
  have hD₁D : D₁ ≤ D := by dsimp only [D]; linarith
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, hLestimate⟩ :=
    hestimate A hAn x₀ hx₀ hA hlower hupper
  refine ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  have hhess := hLestimate b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv L hr.ne'
  have hT (x : E) : T x = L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le L hr hLi
  have hTnormal (x : E) : T x k = (r*c)*x k := by
    rw [hT, hnormal]
    change c*(r*x k) = (r*c)*x k
    ring
  have hcoord (x : E) : (x₀ + T x) k = (r*c)*x k := by
    simp only [PiLp.add_apply, hx₀, zero_add, hTnormal]
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + T x ∈ ball x₀ ρ := by
    rw [hT]
    exact scaled_boundary_affine_mem_ball L x₀ hr (Real.sqrt_nonneg Λ) hL hrnear x hx
  have houterbound : ∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z hzk
    by_cases hzR : ‖z‖ ≤ 1
    · have hvb := hbound _ (hnear z hzR) (by
        rw [hcoord]
        exact mul_nonneg (mul_nonneg hr.le hc.le) hzk)
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 :=
        radialCutoff_zero (by norm_num) (by linarith [not_le.mp hzR])
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTi (r*c) (mul_pos hr hc) hTnormal x₀ hx₀
    u (hu.of_le (by norm_num)) H M hH hM houterbound (by simpa only [hT] using hh)
  constructor
  · intro x hx hxk
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) :=
      (ball_subset_ball (min_le_right _ _)) hx
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx' hxk
    have hmore : D₁*M ≤ D*(‖F‖+M) :=
      (mul_le_mul_of_nonneg_right hD₁D hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  · intro x hx hxk y hy hyk
    have hx' : x ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hx
    have hy' : y ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hy
    apply (hhess x hx' hxk y hy' hyk).trans
    gcongr

end OAI.Analysis.PDE.Schauder
end
end WrapFile1514
