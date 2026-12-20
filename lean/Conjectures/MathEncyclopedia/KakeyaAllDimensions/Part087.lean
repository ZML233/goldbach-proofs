import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part079
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part080
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part081
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part082

noncomputable section WrapFile1515
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdLocalFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdLocalFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdLocalSecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdLocalSecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_third_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N μ ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r < ρ/(Real.sqrt Λ+1) ∧ ∃ δ > 0,
      ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ v : EuclideanSpace ℝ (Fin m), ell*‖v‖^2 ≤
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) v)) →
      (∀ v : EuclideanSpace ℝ (Fin m),
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball x₀ ρ, 0 ≤ x k → μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c*z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 4 u →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, x k = 0 →
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
        ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
        ∀ H M Q, 0 ≤ H → 0 ≤ M → 0 ≤ Q → (∀ i, ‖F i‖ ≤ Q) →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
          |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ M) →
        (∀ i, ∀ x ∈ ball x₀ ρ, 0 < x k →
          OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x) →
        (∀ i, i ≠ k → ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
              OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
              OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) y‖ ≤
                H*‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*H+D*(Q+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
            fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ (ε*H+D*(Q+M))*‖x-y‖^α := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨C, hC, hthird⟩ := exists_local_third_holder (m := m) hα.le hμ hN
  obtain ⟨r, hr, hrone, hrnear, δ₀, hδ₀, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell hΛ hN
      (Nb := 0) le_rfl hρ
  let δ := min δ₀ ρ
  have hδ : 0 < δ := lt_min hδ₀ hρ
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/C) (div_pos hε hC)
  refine ⟨C*(D₀+1), mul_pos hC (by linarith), ?_⟩
  intro A hAn x₀ hx₀ hA hlo hhi hdiag
  obtain ⟨L, hLn, hL, hLi, hlocal⟩ := hlocal A hAn x₀ hx₀ hA hlo hhi
  refine ⟨L, hLn, hL, hLi, ?_⟩
  intro u hu hz F H M Q hH hM hQ hFn hb he hcut
  let w (i : Fin m) := OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)
  have hw (i) : ContDiff ℝ 3 (w i) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _
  have heclosed (i) : ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (w i) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x :=
    equation_on_nonnegative_coordinate_patch k isOpen_ball
      (continuous_nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A).continuous
        ((hw i).of_le (by norm_num))) (OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i)).continuous (he i)
  let J := ε/C*H+D₀*(Q+M)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have htangent (i) (hi : i ≠ k) :
      (∀ x ∈ ball x₀ δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (w i)) x‖ ≤ J) ∧
      ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (w i)) x-fderiv ℝ (fderiv ℝ (w i)) y‖ ≤ J*‖x-y‖^α := by
    obtain ⟨hj, hh⟩ := hlocal 0 (by simp) (w i) (hw i) (hz i hi)
      (F i) H M hH hM (hb i hi) (by
        intro x hx hxk
        change OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (w i) x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x + fderiv ℝ (w i) x 0
        simpa only [map_zero, add_zero] using heclosed i x hx hxk) (hcut i hi)
    have hmore : ε/C*H+D₀*(‖F i‖+M) ≤ J := by
      dsimp only [J]
      gcongr
      exact hFn i
    constructor
    · intro x hx hxk
      exact (hj x ((ball_subset_ball (min_le_left _ _)) hx) hxk).2.2.trans hmore
    · intro x hx hxk y hy hyk
      exact (hh x ((ball_subset_ball (min_le_left _ _)) hx) hxk
        y ((ball_subset_ball (min_le_left _ _)) hy) hyk).trans
        (mul_le_mul_of_nonneg_right hmore (Real.rpow_nonneg (norm_nonneg _) _))
  let S : Set E := ball x₀ δ ∩ {x | 0 ≤ x k}
  have hSc (x : S) : (x : E) ∈ ball x₀ ρ :=
    (ball_subset_ball (min_le_right _ _)) x.property.1
  obtain ⟨T, hT, hTn⟩ := hthird S u (hu.of_le (by norm_num)) k A hAn (F k)
    J Q hJ hQ (hFn k)
    (fun i hi x => (htangent i hi).1 x x.property.1 x.property.2)
    (by
      intro i hi x y
      change _ ≤ J*dist (x : E) (y : E)^α
      rw [dist_eq_norm]
      exact (htangent i hi).2 x x.property.1 x.property.2 y y.property.1 y.property.2)
    (fun x => hdiag x (hSc x) x.property.2)
    (fun x => heclosed k x (hSc x) x.property.2)
  have hbudget : C*(J+Q) ≤ ε*H+(C*(D₀+1))*(Q+M) := by
    have hCe : C*(ε/C) = ε := by field_simp
    dsimp only [J]
    nlinarith [mul_nonneg hC.le hM]
  have hTbound : ‖T‖ ≤ ε*H+(C*(D₀+1))*(Q+M) := hTn.trans hbudget
  constructor
  · intro x hx hxk
    let xs : S := ⟨x, hx, hxk⟩
    rw [← hT xs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T xs).trans hTbound
  · intro x hx hxk y hy hyk
    let xs : S := ⟨x, hx, hxk⟩
    let ys : S := ⟨y, hy, hyk⟩
    rw [← hT xs, ← hT ys]
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T xs ys
    have hd : dist xs ys = ‖x-y‖ := by
      change dist x y = ‖x-y‖
      exact dist_eq_norm x y
    rw [hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hTbound (Real.rpow_nonneg (norm_nonneg _) α))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1515

noncomputable section WrapFile1523
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdNormFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdNormFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdNormSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdNormSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdNormThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdNormThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_third_directional_cutoff (k : Fin m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α r M : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 < r) (hM : 0 ≤ M)
    (hrM : r*M < (1/2 : ℝ)/2) :
    ∃ CH > 0, ∀ L : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L.toContinuousLinearMap‖ ≤ M →
      (∃ c > 0, ∀ z : (EuclideanSpace ℝ (Fin m)), L z k = c*z k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → ∀ V, 0 ≤ V →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      ∀ i : Fin m, ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
            OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) x -
          fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
            OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) y‖ ≤
              (CH*(V+‖T‖))*‖x-y‖^α := by
  have himage : MapsTo (id : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) ({x | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact hinclude ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := OAI.Analysis.PDE.Dirichlet.exists_uniform_halfspace_equiv_chart_hessian_bound
    k (id : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) contDiff_id (by norm_num : (0 : ℝ) < 1/2) hr hM
      hrM himage (hΩK := hΩK) hα hα1
  refine ⟨CH, hCH, ?_⟩
  intro L hL hLplane u hu V hV T hT hDu hD₂u i
  obtain ⟨U, hUn, hU0, hU1, hU2⟩ := OAI.Analysis.PDE.Schauder.exists_directional_C2Holder hΩ hΩK hα hV
    u hu T hT hDu hD₂u (EuclideanSpace.single i 1) (by simp)
  have hw : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
  have hh := (hcutoff L hL hLplane _ hw U hU0 hU1 hU2).2
  intro x hx y hy
  apply (show _ ≤ CH*‖U‖*‖x-y‖^α by simpa only [id_eq] using hh x hx y hy).trans
  gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_third_norm_schauder (hm : 3 ≤ m) (k : Fin m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α ell Λ N μ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α, ‖A‖ ≤ N →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0).PosDef →
      (∀ v : (EuclideanSpace ℝ (Fin m)), ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0) v)) →
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball 0 (1/8), 0 ≤ x k → μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 u →
      (∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 →
        OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
      ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α, ∀ B V, 0 ≤ B → 0 ≤ V →
      (∀ i, ‖F i‖ ≤ B) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      (∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+V)) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+V))*‖x-y‖^α := by
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_third_schauder hm k hα hα1 hell hΛ hN hμ (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r*Real.sqrt Λ < (1/2 : ℝ)/2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < Real.sqrt Λ+1)).mp hrnear
    nlinarith
  obtain ⟨CH, hCH, hcutoff⟩ := exists_third_directional_cutoff k hΩ hΩK hinclude
    hα.le hα1.le hr (Real.sqrt_nonneg Λ) hrK
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  refine ⟨D₀+ε+1, by positivity, ?_⟩
  intro A hAn hA hlo hhi hdiag u hu hz F B V hB hV hFn hDu hD₂u he T hT
  obtain ⟨L, hLplane, hL, hLi, hestimate⟩ :=
    hlocal A hAn 0 (by simp) hA hlo hhi hdiag
  have hsmallK (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) : x ∈ K :=
    hinclude ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hx), hxk⟩
  have hcut (i : Fin m) : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) x -
        fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) y‖ ≤
            (CH*(V+‖T‖))*‖x-y‖^α := by
    simpa only [zero_add] using
      hcutoff L hL hLplane u (hu.of_le (by norm_num)) V hV T hT hDu hD₂u i
  have hbound (i) (hi : i ≠ k) (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) :
      |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ V := by
    have hh := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
    have hh' : |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ ‖fderiv ℝ u x‖ := by
      simpa only [OAI.Analysis.PDE.Dirichlet.directionalDerivative, Real.norm_eq_abs,
        PiLp.norm_single, abs_one, mul_one] using hh
    exact hh'.trans (hDu x (hsmallK x hx hxk))
  obtain ⟨hpoint, hholder⟩ := hestimate u hu hz F (CH*(V+‖T‖)) V B
    (by positivity) hV hB hFn hbound he (fun i _ => hcut i)
  have hbudget : ε/(CH+1)*(CH*(V+‖T‖))+D₀*(B+V) ≤ ε*‖T‖+(D₀+ε+1)*(B+V) := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hs : ε/(CH+1)*(CH*(V+‖T‖)) ≤ ε*(V+‖T‖) := by
      calc
        _ = (CH/(CH+1))*(ε*(V+‖T‖)) := by ring
        _ ≤ 1*(ε*(V+‖T‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := one_mul _
    nlinarith
  constructor
  · intro x hx hxk
    exact (hpoint x hx hxk).trans hbudget
  · intro x hx hxk y hy hyk
    exact (hholder x hx hxk y hy hyk).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) α))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1523

noncomputable section WrapFile1524
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure FlatThirdEquation (k : Fin m) (K : Set (EuclideanSpace ℝ (Fin m))) (α ell Λ N B V : ℝ) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) where
  coefficient : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  source : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  norm_coefficient : ‖coefficient‖ ≤ N
  norm_source : ∀ i, ‖source i‖ ≤ B
  positive : (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0).PosDef
  lower : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v)
  upper : ∀ v, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v) ≤ Λ*‖v‖^2
  diagonal : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ell ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient x k k
  trace : ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 → OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0
  first : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V
  second : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V
  equation : ∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
    OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient) (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (source i) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometry_chart_nondivergence_eq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] Y)
    (J A : (EuclideanSpace ℝ (Fin m)) → Y →L[ℝ] Y) (b : (EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ)
    (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric)
    (hb : b x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J x) (A x)))) :
    OAI.Analysis.PDE.Schauder.nondivergenceOperator b u x = ellipticTrace
      (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u x := by
  have hs : (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J x) (A x))).toLinearMap.IsSymmetric := by
    rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_pullback]
    exact OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric _ _ (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ hA)
  have he := OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator
    (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u hu x hs
  apply Eq.trans _ he.symm
  simp only [OAI.Analysis.PDE.Schauder.nondivergenceOperator,hb]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdDataFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdDataFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdDataSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdDataSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdDataEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdDataEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_flat_third_equation
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ell' Λ' N' B V, 0 < ell' ∧ 0 ≤ Λ' ∧ 0 ≤ N' ∧ 0 < B ∧ 0 < V ∧
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
        Nonempty (FlatThirdEquation k (e ⁻¹' closure S) α ell' Λ' N' B V p.flatFunction) := by
  have hz : e (0 : (EuclideanSpace ℝ (Fin m))) ∈ closure S := hinclude ⟨by simp,by simp⟩
  have hne : (closure S).Nonempty := ⟨e 0,hz⟩
  obtain ⟨C,M,hC,hM,hcoefficient⟩ := exists_global_elliptic_chart_matrix e G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hne hcompact hconv.closure hGK hdiam hinv
    hα.le hα1.le hell hΛ
  obtain ⟨B,hB,hsource⟩ := exists_uniform_coordinate_log_chart_sources e hΩK hΩ hS
    hconv hcompact hdiam G P hG hP hGK hGΩ (fun x hx => hinv x (subset_closure hx))
    B₀ hB₀ hα.le hα1.le hR hN hZ
  obtain ⟨V,hV,hlower⟩ := exists_chart_remainder_lower_bound e G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK (hΩK := hΩK) hα.le hα1.le hR
  refine ⟨ell/M^2,Λ*M^2,C*N,B,V,by positivity,by positivity,by positivity,hB,hV,?_⟩
  intro p
  obtain ⟨a,han,ha,hap⟩ := hcoefficient
    (fun x => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots p.u x)) p.A p.value_A
    (fun _ _ => OAI.Analysis.PDE.Dirichlet.logRealOperator_isSymmetric _) p.lower p.upper
  obtain ⟨Q,hQn,hQ⟩ := hsource p.u p.f p.U (p.smooth.of_le (by norm_num)) p.norm_U p.value_U
    p.A p.W p.norm_A p.norm_W p.value_A p.value_W p.source_differentiable p.equation
  have hflatne : (e ⁻¹' closure S).Nonempty := ⟨0,hz⟩
  have hcomplete : IsComplete (e ⁻¹' closure S) := (isClosed_closure.preimage e.continuous).isComplete
  have hflatconv : Convex ℝ (e ⁻¹' closure S) := hconv.closure.linear_preimage e.toLinearEquiv.toLinearMap
  have hext (i : Fin m) := exists_convex_holder_extension hflatne hcomplete hflatconv hα.le (Q i)
  choose F hF hFn using hext
  have hp := hap 0 hz
  have hv := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U p.value_U p.first_U p.second_U
  have hψ := p.flatFunction_contDiff hG hB₀
  refine ⟨{
    coefficient := a
    source := F
    norm_coefficient := han.trans (mul_le_mul_of_nonneg_left p.norm_A hC.le)
    norm_source := fun i => (hFn i).trans (hQn i)
    positive := hp.1
    lower := hp.2.1
    upper := hp.2.2.1
    diagonal := ?_
    trace := ?_
    first := ?_
    second := ?_
    equation := ?_ }⟩
  · intro x hx hxk
    exact (hap x (hinclude ⟨(closedBall_subset_closedBall (by norm_num))
      (ball_subset_closedBall hx),hxk⟩)).2.2.2 k
  · apply coordinate_tangent_zero_of_trace k p.flatFunction (hψ.of_le (by norm_num))
    intro x hx hxk
    exact sub_eq_zero.mpr (p.trace x hx hxk)
  · intro x hx
    exact (hv x hx).1
  · intro x hx
    exact (hv x hx).2
  · intro i x hx hxk
    have hxs := hinterior x hx hxk
    rw [isometry_chart_nondivergence_eq e
      (fun z => fderiv ℝ P (G (e z)))
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots p.u (G (e z))))
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value a) _
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hψ (m := 2) (by norm_num) _)
      x (OAI.Analysis.PDE.Dirichlet.logRealOperator_isSymmetric _) (ha x (subset_closure hxs))]
    exact (hQ i x hxs).trans (hF i ⟨x,subset_closure hxs⟩).symm

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1524

noncomputable section WrapFile1525
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdEstimateFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdEstimateFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdEstimateSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdEstimateSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdEstimateThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdEstimateThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonlinear_boundary_third_estimate
    (hm : 3 ≤ m) (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x‖ ≤ ε*‖T‖+D) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) y‖ ≤
            (ε*‖T‖+D)*‖x-y‖^α := by
  obtain ⟨ell',Λ',N',B,V,hell',hΛ',hN',hB,hV,hdata⟩ :=
    exists_uniform_flat_third_equation e k hΩK hΩ hS hconv hcompact hdiam hinclude hinterior
      G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨δ,hδ,hestimate⟩ := boundary_third_norm_schauder hm k
    (isOpen_empty : IsOpen (∅ : Set (EuclideanSpace ℝ (Fin m)))) (empty_subset (e ⁻¹' closure S)) hinclude
    hα hα1 hell' hΛ' hN' hell'
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,he⟩ := hestimate ε hε
  refine ⟨D*(B+V),by positivity,?_⟩
  intro p T hT
  obtain ⟨d⟩ := hdata p
  exact he d.coefficient d.norm_coefficient d.positive d.lower d.upper d.diagonal
    p.flatFunction (p.flatFunction_contDiff hG hB₀) d.trace d.source B V hB.le hV.le
    d.norm_source d.first d.second d.equation T hT

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1525

noncomputable section WrapFile1528
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdReturnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdReturnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdReturnSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdReturnSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdReturnThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdReturnThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_halfball_estimate_isometry_return
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    {δ C α : ℝ}
    (hn : ∀ x ∈ ball 0 δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ C)
    (hh : ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤ C*‖x-y‖^α) :
    (∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C) ∧
    ∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ∀ y ∈ ball 0 δ, 0 ≤ e.symm y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*‖x-y‖^α := by
  have hi (x : E) (hx : x ∈ ball 0 δ) : e.symm x ∈ ball 0 δ := by
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hx
  constructor
  · intro x hx hxk
    have h := hn (e.symm x) (hi x hx) hxk
    simpa only [OAI.Analysis.PDE.Schauder.norm_third_isometry_comp e u hu,e.apply_symm_apply] using h
  · intro x hx hxk y hy hyk
    have h := hh (e.symm x) (hi x hx) hxk (e.symm y) (hi y hy) hyk
    simpa only [OAI.Analysis.PDE.Schauder.norm_third_sub_isometry_comp e u hu,e.apply_symm_apply,← map_sub,e.symm.norm_map] using h

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1528

noncomputable section WrapFile0577
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_spatialPiCoordinates (d : ℕ) :
    MeasurePreserving (spatialPiCoordinates d) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm).comp
    (PiLp.volume_preserving_ofLp (Option (Fin d)))
  convert h using 1
  ext y i
  simp [spatialPiCoordinates_apply, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalPacketSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    (OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ)) :=
  (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).trans
    (((spatialPiCoordinates d).symm.toHomeomorph.toMeasurableEquiv).prodCongr
      (MeasurableEquiv.refl _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketSplit_symm (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    (physicalPacketSplit d).symm (y, q) = spatialPacketEmbedding d y q := by
  change OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q = _
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact spatialPiCoordinates_apply y i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketSplit_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalPacketSplit d y = (physicalSpatialRealVector d y, OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  apply (physicalPacketSplit d).symm.injective
  rw [MeasurableEquiv.symm_apply_apply, physicalPacketSplit_symm]
  apply (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).injective
  change OAI.Analysis.PDE.Green.physicalSpatialEquiv d y =
    OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _)
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, physicalSpatialRealVector]
  · exact (OAI.Analysis.PDE.Green.physicalSpatialProjection_eq d y).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_physicalPacketSplit (d : ℕ) :
    MeasurePreserving (physicalPacketSplit d) := by
  have hi := MeasurePreserving.symm (spatialPiCoordinates d).toHomeomorph.toMeasurableEquiv
    (measurePreserving_spatialPiCoordinates d)
  apply (OAI.Analysis.PDE.Green.measurePreserving_physicalSpatialEquiv d).trans
  simp only [Measure.volume_eq_prod]
  convert hi.prod (MeasurePreserving.id (volume : Measure (Option (Fin d) → ℂ))) using 1
  ext p
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketSplit_setIntegral {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    {T : Set (Option (Fin d) → ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f ((physicalPacketSplit d) ⁻¹' (S ×ˢ T))) :
    (∫ y in (physicalPacketSplit d) ⁻¹' (S ×ˢ T), f y) =
      ∫ q in T, ∫ x in S, f (spatialPacketEmbedding d x q) := by
  let e := physicalPacketSplit d
  have hST : MeasurableSet (S ×ˢ T) := hS.prod hT
  have hpre : MeasurableSet (e ⁻¹' (S ×ˢ T)) := hST.preimage e.measurable
  have hmp := (measurePreserving_physicalPacketSplit d).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hpre).mpr hf)
  have heq : (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) =
      (S ×ˢ T).indicator (fun p => f (spatialPacketEmbedding d p.1 p.2)) := by
    ext p
    have hp : e.symm p ∈ e ⁻¹' (S ×ˢ T) ↔ p ∈ S ×ˢ T := by
      change e (e.symm p) ∈ S ×ˢ T ↔ _
      rw [e.apply_symm_apply]
    by_cases h : p ∈ S ×ˢ T
    · rw [Set.indicator_of_mem (hp.mpr h), Set.indicator_of_mem h]
      congr 1
      exact physicalPacketSplit_symm d p.1 p.2
    · rw [Set.indicator_of_notMem (fun hc => h (hp.mp hc)), Set.indicator_of_notMem h]
  change Integrable (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) volume at hi
  rw [heq] at hi
  have hip := (integrable_indicator_iff hST).mp hi
  rw [← integral_indicator hpre, ← hmp.integral_comp e.symm.measurableEmbedding, heq,
    integral_indicator hST]
  rw [Measure.volume_eq_prod] at hip ⊢
  rw [setIntegral_prod _ hip]
  exact integral_integral_swap (by simpa only [Measure.prod_restrict, IntegrableOn, Function.uncurry_def] using hip)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0577

noncomputable section WrapFile0583
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPacketEmbedding_eq_coordinates (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (q : Option (Fin d) → ℂ) :
    spatialPacketEmbedding d y q = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q := by
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact (spatialPiCoordinates_apply y i).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialFiberEquiv_physicalEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv L (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (L x) q := by
  ext ⟨i, α⟩
  fin_cases α <;>
    simp [spatialFiberEquiv_apply, spatialFiberChange, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPacketEmbedding_lattice {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (spatialPacketEmbedding d y q) =
      spatialPacketEmbedding d ((100 : ℝ) • R y) q := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialFiberEquiv_physicalEmbedding,
    sideHundredLattice_apply, spatialFramePi_apply, spatialPacketEmbedding_eq_coordinates, map_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPiCoordinates_mem_unitCube {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    spatialPiCoordinates d y ∈ Icc (0 : Fin (d + 1) → ℝ) 1 ↔
      y.ofLp ∈ Icc (0 : Option (Fin d) → ℝ) 1 := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hl ((finSuccEquiv d).symm i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hu ((finSuccEquiv d).symm i)
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply] using hl (finSuccEquiv d i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply] using hu (finSuccEquiv d i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketSplit_latticeCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ =
      (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
        {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}) := by
  let L := sideHundredLattice (spatialFramePi R)
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    let x := (physicalPacketSplit d v).1
    let q := (physicalPacketSplit d v).2
    have hv' : v = spatialPacketEmbedding d x q := by
      rw [← physicalPacketSplit_symm]
      exact ((physicalPacketSplit d).symm_apply_apply v).symm
    change physicalPacketSplit d (spatialFiberEquiv L v) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
    rw [hv', spatialPacketEmbedding_lattice, physicalPacketSplit_apply,
      spatialPacketEmbedding_real, spatialPacketEmbedding_projection]
    have hc : spatialPiCoordinates d x ∈ Icc 0 1 ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 := by
      rw [hv', spatialPacketEmbedding_eq_coordinates] at hv
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈
        Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hv
      simpa only [MeasurableEquiv.apply_symm_apply, Set.mem_prod, Set.mem_ofPred_eq] using hv
    exact ⟨⟨x.ofLp, (spatialPiCoordinates_mem_unitCube x).mp hc.1, rfl⟩, hc.2⟩
  · intro hw
    change physicalPacketSplit d w ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hw
    rw [physicalPacketSplit_apply] at hw
    obtain ⟨⟨x, hx, hxeq⟩, hq⟩ := hw
    let v := spatialPacketEmbedding d (spatialFromCoordinates x) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
    refine ⟨v, ?_, ?_⟩
    · change OAI.Analysis.PDE.Green.physicalSpatialEquiv d v ∈ Icc 0 1 ×ˢ _
      rw [show v = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d
        (spatialPiCoordinates d (spatialFromCoordinates x)) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
        from spatialPacketEmbedding_eq_coordinates _ _ _]
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈ _
      rw [MeasurableEquiv.apply_symm_apply]
      exact ⟨(spatialPiCoordinates_mem_unitCube _).mpr hx, hq⟩
    · change spatialFiberEquiv L (spatialPacketEmbedding d (spatialFromCoordinates x)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)) = w
      rw [spatialPacketEmbedding_lattice, show (100 : ℝ) • R (spatialFromCoordinates x) =
        physicalSpatialRealVector d w from hxeq, ← physicalPacketSplit_symm,
        ← physicalPacketSplit_apply, MeasurableEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_physicalLatticeFiber {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    (hT : MeasurableSet {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ)) :
    (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ, f y) =
      ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0},
        ∫ x in physicalSpatialCell R, f (spatialPacketEmbedding d x q) := by
  rw [physicalPacketSplit_latticeCell] at hf ⊢
  rw [physicalPacketSplit_setIntegral (isCompact_closedPhysicalSpatialCell R).measurableSet hT hf]
  apply integral_congr_ae
  filter_upwards [] with q
  exact integral_closedPhysicalSpatialCell R _

end OAI.Analysis.PDE.Concentration
end
end WrapFile0583

noncomputable section WrapFile0690
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_spatialPacketEmbedding (d : ℕ) :
    Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
      spatialPacketEmbedding d p.1 p.2) := by
  simp only [spatialPacketEmbedding_eq_coordinates]
  change Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
    (physicalSpatialSplit d).symm (spatialPiCoordinates d p.1, p.2))
  exact (physicalSpatialSplit d).symm.continuous.comp
    (((spatialPiCoordinates d).continuous.comp continuous_fst).prodMk continuous_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_packetClosedCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsCompact ((physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0})) := by
  have h := ((isCompact_closedPhysicalSpatialCell R).prod
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 0 (by norm_num))).image
      (continuous_spatialPacketEmbedding d)
  convert h using 1
  ext y
  constructor
  · intro hy
    refine ⟨physicalPacketSplit d y, hy, ?_⟩
    dsimp only
    rw [← physicalPacketSplit_symm, MeasurableEquiv.symm_apply_apply]
  · rintro ⟨p, hp, rfl⟩
    change physicalPacketSplit d (spatialPacketEmbedding d p.1 p.2) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}
    rw [← physicalPacketSplit_symm, MeasurableEquiv.apply_symm_apply]
    exact hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_packet_weighted_physicalCell {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hu : ContinuousOn u {y | spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0}) :
    IntegrableOn (fun y => (-u y) *
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re)
      (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
  let S := (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0})
  have hS := isCompact_packetClosedCell R a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
  have hp (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hy : y ∈ S) :
      spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 := by
    change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0} at hy
    rw [physicalPacketSplit_apply] at hy
    exact hy.2
  have huc : ContinuousOn u S := hu.mono (fun y hy => hp y hy)
  have hAc : ContinuousOn (fun y =>
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re) S := by
    intro y hy
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
      ((hp y hy).trans (show (0 : ℝ) ≤ 1 by norm_num))
    have hn : physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ∈
        OAI.Analysis.Calculus.Current.currentNonzeroDomain d := by
      change (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).2 none ≠ 0
      rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact hreg.1
    have hc := (latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hn).continuousAt
    have hf : Continuous (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) :=
      (OAI.Analysis.PDE.Green.continuous_fiberEmbedding (d + 1) 3).comp (continuous_const.prodMk continuous_id)
    have htc : Continuous (OAI.Analysis.Calculus.Current.timeComponent (d := d)) := by
      unfold OAI.Analysis.Calculus.Current.timeComponent
      apply Continuous.div_const
      apply Quaternion.continuous_re.comp
      fun_prop
    have hpnull : Continuous (physicalToNullCurrentPoint d) := by
      unfold physicalToNullCurrentPoint
      fun_prop
    simp only [physicalLatticeCurrent_time_entry]
    exact (htc.continuousAt.comp (hc.comp (x := y)
      (f := fun y => physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))
      (hpnull.comp hf).continuousAt)).continuousWithinAt
  apply ((huc.neg.mul hAc).integrableOn_compact (μ := volume) hS).mono_set
  rw [physicalPacketSplit_latticeCell]
  exact preimage_mono (Set.prod_mono subset_rfl (fun q hq =>
    show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0 from
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0 from hq).le))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0690

noncomputable section WrapFile0653
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combinedEnergyDensity_congr_germ {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A A' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    {B B' u u' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s}
    (hA : A x = A' x) (hB : B =ᶠ[𝓝 x] B') (hu : u =ᶠ[𝓝 x] u') :
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x = OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A' B' u' x := by
  have hH (t : ℝ) : OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B' y + t * u' y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hB, hu] with y hBy huy
    rw [hBy, huy]
  simp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, OAI.Analysis.PDE.Green.spatialPencilEnergyDensity, hH, hA, hu.eq_of_nhds]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLatticeEnergyCell_fiber_defining_neg {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) < 0 := by
  rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell] at hy
  change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0} at hy
  rw [physicalPacketSplit_apply] at hy
  simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, Set.mem_ofPred_eq] using hy.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysical_fields_eq_near_fiber {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalBackground d := by
  apply extendedPhysical_fields_eq_near R h a ha κ cR cI v
  · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  · exact (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysical_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  obtain ⟨hA, hB⟩ := extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy
  apply combinedEnergyDensity_congr_germ e lam hA.eq_of_nhds _ Filter.EventuallyEq.rfl
  filter_upwards [hB] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_packetCombinedEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u)
      {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖} := by
  apply (contDiffOn_physicalLatticeCombinedEnergy R a ha e lam
    (contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v)
    (contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)) hu).congr
  intro z hz
  exact (extendedPhysical_energy_eq R h a ha κ cR cI v e lam u z hz.le).symm

end OAI.Analysis.PDE.Concentration
end
end WrapFile0653

noncomputable section WrapFile0676
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalLatticeCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (extendedPhysicalLatticeCurrent R h a ha κ cR cI v x).IsHermitian := by
  by_cases hx : physicalNullHeight d x = 0
  · have hz := (awayZeroCutoff_eq_zero_near a ha).eq_of_nhds
    simp only [extendedPhysicalLatticeCurrent, awayZeroExtension, hx, hz, Pi.zero_apply,
      zero_smul]
    exact isHermitian_zero
  · have hA := physicalLatticeCurrent_isHermitian R h a hh κ cR cI v x hx
    change (awayZeroCutoff a ha (physicalNullHeight d x) •
      physicalLatticeCurrent R h a κ cR cI v x)ᴴ = _
    apply funext
    intro i
    apply funext
    intro j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul]
    exact congrArg (fun q : Quaternion ℝ => awayZeroCutoff a ha (physicalNullHeight d x) • q)
      (congrFun (congrFun hA i) j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalLatticeCurrent_cellPeriod {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (j : Fin (d + 1))
    (hfreq : ∀ k, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v (x + physicalCellPeriod c R j) =
      extendedPhysicalLatticeCurrent R h a ha κ cR cI v x := by
  rw [physicalCellPeriod_eq]
  have hp := extendedPhysicalLatticeCurrent_periodic R h a ha κ cR cI v
    (finSuccEquiv d j) hfreq
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
    (sub_add_cancel x _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalBackground_cellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalBackground d a ha (x + physicalCellPeriod c R j) =
      extendedPhysicalBackground d a ha x := by
  rw [physicalCellPeriod_eq]
  have hp := extendedPhysicalBackground_periodic d a ha
    ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (extendedPhysicalBackground d a ha) (sub_add_cancel x _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalNullHeight_ne_zero_on_domain {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
    physicalNullHeight d x ≠ 0 :=
  norm_pos_iff.mp (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x hx.1.1.le hx.2.le))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalBackground_scaled_hessian {d : ℕ} (a : ℝ) (ha : 0 < a)
    (lam : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha y) x =
      lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x := by
  have hg := awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous
    (physicalBackground d) (physicalNullHeight_on_closed_fiber d a ha x ht hr)
  rw [show (fun y => lam * extendedPhysicalBackground d a ha y) =
    (fun y => lam • extendedPhysicalBackground d a ha y) from rfl,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.threeSlots ((contDiff_extendedPhysicalBackground d a ha).of_le (by simp))]
  change extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d at hg
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots hg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_hessian_posSemidef {d : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x)).PosSemidef := by
  rw [physicalBackground_hessian_rank_one d x hx, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.OLinearAlgebra.Moore.complexify_outer_posSemidef _).smul (by norm_num)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0676

noncomputable section WrapFile0691
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_combined_energy_comparison {n : ℕ} {ι : Type*} [Fintype ι]
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y) = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (physicalLatticeCurrent R₀ h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R₀ h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a)
      (physicalLatticeCurrent R₀ h a κ cR cI v) B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_spatial_defining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht'
  let L := sideHundredLattice (spatialFramePi R₀)
  let M := spatialCellLatticeMap c L
  let r := fun y => R (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y)
  let cp := OAI.Analysis.PDE.Green.physicalOptionCoordinates c
  let lo := OAI.Analysis.PDE.Green.physicalBoxLower cp
  let hi := OAI.Analysis.PDE.Green.physicalBoxUpper cp
  have hcell : (spatialFiberEquiv L '' OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} := by
    rw [OAI.Analysis.PDE.Green.physicalSpatialFiber_eq_cell c a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' hneg]
    exact (spatialLattice_sublevel_image c L lo hi R).symm
  have hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R₀ a =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} :=
    (physicalLatticeEnergyCell_fiber R₀ a z).trans hcell
  have hface : CompatibleLatticeFaces c M lo hi r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_spatial_lattice_faces c L R hbound
    intro p j y
    exact OAI.Analysis.PDE.Green.cofactor_firstFlux_periodic_add e
      (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) (spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have hm := integrable_packet_weighted_physicalCell R₀ h a hh ha κ cR cI v z ht
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z).continuous.continuousOn
  rw [hcell] at hm
  have hc := setFiberCombinedEnergy_comparison_lattice_integrable e lam hlam c M lo hi
    (OAI.Analysis.PDE.Green.physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).contDiff) hfiber
    (physicalLatticeCurrent R₀ h a κ cR cI v) hB hu hm (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at hc ⊢
  rw [physicalLatticeEnergyCell_fiber] at hc
  refine ⟨?_, hc⟩
  apply le_trans (mul_nonneg (by positivity) ?_) hc.1
  have hS : MeasurableSet (spatialFiberEquiv L ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
    rw [hcell]
    exact (measurableSet_euclideanLatticeCell c M lo hi).inter
      (isOpen_lt ((hR.of_le (by norm_num : (0 : ℕ∞ω) ≤ 3)).continuous.comp
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).continuous) continuous_const).measurableSet
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.OLinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0691

noncomputable section WrapFile0692
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackground_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalBackground d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) y := by
  simp only [physicalBackground, physicalToNullCurrentPoint_imaginary,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialBackgroundFunction, Function.comp_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalBackground_spatialPeriod {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    extendedPhysicalBackground d a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      extendedPhysicalBackground d a ha (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  have hp : OAI.Analysis.PDE.Green.physicalSpatialProjection d (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      OAI.Analysis.PDE.Green.physicalSpatialProjection d y := by
    ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, spatialFiberEquiv_apply, spatialFiberChange,
      OAI.Analysis.PDE.Dirichlet.coordinateVector]
  simp only [extendedPhysicalBackground, awayZeroExtension, physicalNullHeight,
    physicalBackground, physicalToNullCurrentPoint_imaginary, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_outer_exists {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin n → Quaternion ℝ) :
    ∃ w : Fin n → Quaternion ℝ, c • OAI.Analysis.Calculus.Quaternion.outer v = OAI.Analysis.Calculus.Quaternion.outer w := by
  refine ⟨Real.sqrt c • v, ?_⟩
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.Calculus.Quaternion.outer, Matrix.smul_apply, Pi.smul_apply, Quaternion.star_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, Real.sq_sqrt hc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysicalBackground_fiber_rank_one {d : ℕ}
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (hlam : 0 ≤ lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hr : spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    ∃ w : Fin (d + 1) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w := by
  have ht' : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1‖ := by
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  have hr' : OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hr
  have hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0 := norm_pos_iff.mp
    (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha _ ht' hr'))
  rw [OAI.Analysis.PDE.Green.quaternionHessian_fiberEmbedding OAI.Analysis.Calculus.Quaternion.threeSlots
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by simp)),
    extendedPhysicalBackground_scaled_hessian a ha lam _ ht' hr',
    physicalBackground_hessian_rank_one d _ hy, smul_smul]
  exact scaled_outer_exists (mul_nonneg hlam (by norm_num)) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem extendedPhysical_background_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  have hg := (extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy).2
  apply combinedEnergyDensity_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots lam rfl _ Filter.EventuallyEq.rfl
  filter_upwards [hg] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem actual_packet_energy_comparison {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ} (hu : ContDiff ℝ 3 u)
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)), u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
            lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground (n + 1) x) u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let B := fun x => lam * extendedPhysicalBackground (n + 1) a ha x
  have hB : ContDiff ℝ 3 B :=
    (contDiff_const.mul (contDiff_extendedPhysicalBackground (n + 1) a ha)).of_le (by simp)
  have hmem (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R a := by
    rwa [physicalLatticeEnergyCell_fiber]
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have hg := (extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht (hmem y hy)).2
    have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) := by
      unfold OAI.Analysis.PDE.Green.fiberEmbedding
      fun_prop
    filter_upwards [hg.comp_tendsto hc.continuousAt] with w hw
    change extendedPhysicalBackground (n + 1) a ha (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) =
      physicalBackground (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) at hw
    dsimp only [B]
    rw [hw, physicalBackground_fiber]
  have hb := packet_combined_energy_comparison R h a hh ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam hlam z ht ht'
    hB hu (fun j y => congrArg (fun q : ℝ => lam * q)
      (extendedPhysicalBackground_spatialPeriod _ a ha z j y)) huperiod huz hu0
    (fun y hy => by rw [hH y hy]; exact hpos y hy)
    (fun y hy => extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y (by
      have hr := (physicalLatticeEnergyCell_fiber_defining_neg R a z (hmem y hy)).le
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hr))
    (fun y hy => by rw [hH y hy]; exact heq y hy)
  dsimp only at hb ⊢
  dsimp only [B] at hb
  rw [extendedPhysical_background_energy_eq R h a ha κ cR cI v lam u z ht] at hb
  exact hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0692

noncomputable section WrapFile0693
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_fiberEmbedding_at {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hf : ContDiffAt ℝ 2 f (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => f (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)).submatrix Fin.succ Fin.succ := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hc : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => OAI.Analysis.PDE.Green.fiberEmbedding n s z x) := by
    unfold OAI.Analysis.PDE.Green.fiberEmbedding
    fun_prop
  have hgeq : (fun x => g (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) =ᶠ[𝓝 y]
      (fun x => f (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) := heq.comp_tendsto hc.continuousAt
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hgeq,
    OAI.Analysis.PDE.Green.quaternionHessian_fiberEmbedding e hg, OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e heq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPotential_spatial_hessian_at {d : ℕ} (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hu : ContDiffAt ℝ 2 u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))
    (hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z w)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun x => lam * physicalBackground d x + u x)
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).submatrix Fin.succ Fin.succ := by
  have hf : ContDiffAt ℝ 2 (fun x => lam * physicalBackground d x + u x)
      (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) :=
    (contDiffAt_const.mul ((contDiffAt_physicalBackground d _ hy).of_le (by simp))).add hu
  simpa only [physicalBackground_fiber] using quaternionHessian_fiberEmbedding_at OAI.Analysis.Calculus.Quaternion.threeSlots z y hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPotential_spatial_hessian {d : ℕ} (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ 2 u)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z w)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun x => lam * physicalBackground d x + u x)
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).submatrix Fin.succ Fin.succ :=
  packetPotential_spatial_hessian_at lam z y hu.contDiffAt hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_coordinateVector_eq_packetEmbedding {d : ℕ} (j : Fin (d + 1)) :
    (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) =
      spatialPacketEmbedding d (EuclideanSpace.single (finSuccEquiv d j) 1) 0 := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialPiCoordinates_single]
  ext ⟨i, α⟩
  fin_cases α <;> simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, Pi.single_apply, eq_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberEmbedding_add_packetEmbedding_real {d : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (v : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialPacketEmbedding d v 0) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y - physicalSpatialTranslate v := by
  rw [spatialPacketEmbedding_eq_coordinates]
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, physicalSpatialTranslate_time,
      physicalSpatialTranslate_imaginary]
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, physicalSpatialTranslate_spatial,
      physicalSpatialTranslate_imaginary, spatialPiCoordinates_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCellPeriod_to_fiberPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice,
    fiberEmbedding_add_packetEmbedding_real]
  simpa only [physicalCellPeriod_eq, sub_eq_add_neg] using hp j (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0693

noncomputable section WrapFile0694
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module Function OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_of_basis_periods {E P V W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hp : ∀ i, Periodic f (e.symm (b i, 0))) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f := by
  have hall : ∀ p ∈ Submodule.span ℤ (range b), Periodic f (e.symm (p, 0)) := by
    intro p hp'
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hp i
    | zero =>
      intro x
      change f (x + e.symm 0) = f x
      rw [map_zero, add_zero]
    | add x y hx hy hpx hpy =>
      have he : e.symm (x + y, 0) = e.symm (x, 0) + e.symm (y, 0) := by
        rw [← map_add]
        simp
      rw [he]
      exact hpx.add_period hpy
    | smul a x hx hpx =>
      have he : e.symm (a • x, 0) = a • e.symm (x, 0) := by
        rw [← map_zsmul]
        simp
      rw [he]
      exact hpx.zsmul a
  intro x l
  have he : e.symm ((e x).1 + (l : P), (e x).2) = x + e.symm ((l : P), 0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  rw [he]
  exact hall l l.property x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetSpatialBasis {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
  (Pi.basisFun ℝ (Fin (d + 1))).map (sideHundredLattice (spatialFramePi R)).toLinearEquiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetSpatialBasis_period {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (j : Fin (d + 1)) :
    (physicalSpatialSplit d).symm (packetSpatialBasis R j, 0) =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_eq_coordinates,
    spatialPiCoordinates_single, spatialFiberEquiv_physicalEmbedding,
    physicalSpatialSplit_symm]
  congr 1
  simp [packetSpatialBasis]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_fiber_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) (packetSpatialBasis R)
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)) := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [packetSpatialBasis_period]
  exact physicalCellPeriod_to_fiberPeriod c R hp z j

end OAI.Analysis.PDE.Concentration
end
end WrapFile0694

noncomputable section WrapFile0763
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packetEnergy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι]
      (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ), 0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
      (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ), ContDiff ℝ ∞ u →
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u
    ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hc⟩ := exists_latticeEnergy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro d ι inst R h a hh ha ha4 κ cR cI v e lam u hu F δ hδ hw hn θ
  let A' := extendedPhysicalLatticeCurrent R h a ha κ cR cI v
  let B' := fun x => lam * extendedPhysicalBackground d a ha x
  let F' := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A' B' u
  have heq (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) : F' z = F z :=
    extendedPhysical_energy_eq R h a ha κ cR cI v e lam u z hz
  have hw' (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (hη : ContDiff ℝ ∞ η)
      (hs : HasCompactSupport η) (haη : tsupport η ⊆ physicalEnergyAnnulus a)
      (hp : ∀ z, 0 ≤ η z) : (∫ z, Δ η z * F' z) ≤ δ * ∫ z, η z := by
    have hi : (∫ z, Δ η z * F' z) = ∫ z, Δ η z * F z := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : Δ η z = 0
      · simp only [hz, zero_mul]
      · rw [heq z (haη (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le]
    rw [hi]
    exact hw η hη hs haη hp
  have hn' (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) : 0 ≤ F' z := by
    rw [heq z hz.1.le]
    exact hn z hz
  have hb := hc d R a ha ha4 e lam A'
    (contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v)
    B' u (contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)) hu δ hδ hw' hn' θ
  have hcyl (t r φ : ℝ) (hr : a ≤ r) :
      F' (cylinderEnergyEquiv (cylinderPoint t r φ)) =
        F (cylinderEnergyEquiv (cylinderPoint t r φ)) := by
    apply heq
    simpa only [energyComplexTime_cylinderEnergyEquiv, cylinderComplexEquiv_point,
      Complex.norm_polarCoord_symm, abs_of_nonneg (ha.le.trans hr)] using hr
  have h2 : a ≤ 2 * a := by linarith
  have h4 : a ≤ 4 * a := by linarith
  change (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F' (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
    C * (1 + |Real.log (2 * a)|) ^ 3 *
      (F' (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) at hb
  simp_rw [hcyl _ (2 * a) _ h2, hcyl _ (4 * a) _ h4] at hb
  exact hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0763
