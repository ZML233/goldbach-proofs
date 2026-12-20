import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part057
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part061
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part062
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part063

noncomputable section WrapFile1594
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_hessian_holder_of_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m))
    {s α H N : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)),
      ∀ y ∈ ball x₀ (s / (N + 1)),
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) _ (hinv y hy))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1594

noncomputable section WrapFile0668
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_tangent_local
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) {r u v : E → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (x : E) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0)
    (hnormal : (∑ i, ∑ j, K i j x *
      (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · simp only [hd, r_zero_apply, zero_mul, Finset.sum_const_zero]
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    huz.mono (fun y hy hyr => hy (hyr.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (hr.hasStrictFDerivAt (by norm_num)) hd (hu.differentiable (by norm_num) x) hz
  have hux : u x = 0 := huz.self_of_nhds hx
  have hflux (i : I) : secondGreenFlux d K u v i x =
      -v x * (∑ j, K i j x * (a * fderiv ℝ r x (d j))) := by
    unfold secondGreenFlux
    rw [hux, zero_mul, zero_sub]
    simp only [realFlux, ha, r_smul_apply, smul_eq_mul]
    ring
  calc
    _ = -(v x * a) * (∑ i, ∑ j, K i j x *
        (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) := by
      simp only [hflux, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hnormal]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_pencil_tangential_kernel_local {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hrne : fderiv ℝ r x ≠ 0) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) (v : Fin n → Quaternion ℝ)
    (hRv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0)
    (hBv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0)
    (horth : star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    ∃ a : Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x *ᵥ v =
      fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a := by
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    huz.mono (fun y hy hyr => hy (hyr.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
    hrne (hu.differentiable (by norm_num) x) hz
  obtain ⟨l, hl⟩ := OAI.Analysis.PDE.Dirichlet.boundary_quaternionHessian_decomposition e hr hu hrne hz ha
  refine ⟨t • (star l ⬝ᵥ v), ?_⟩
  rw [quaternionHessian_add_mul e hB hu t x, hl]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hBv, hRv,
    quaternion_tensor_mulVec, horth, mul_zero, smul_zero, zero_add]
  funext i
  change t • (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (star l ⬝ᵥ v) + 0) =
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (t • (star l ⬝ᵥ v))
  rw [add_zero]
  exact (mul_smul_comm t (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i) (star l ⬝ᵥ v)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_pencil_normal_cofactor_zero_local {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0)
    (hcommon : ∃ v : Fin n → Quaternion ℝ, v ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x))
      (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · have hg : OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x = 0 := by
      funext i
      simp [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd]
    simp [hg, OAI.Analysis.PDE.Dirichlet.quaternionForm]
  obtain ⟨v, hv, hRv, hBv, horth⟩ := hcommon
  obtain ⟨a, ha⟩ := boundary_pencil_tangential_kernel_local e hr hu hB t x hd hx huz v hRv hBv horth
  exact OAI.OLinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add (contDiff_const.mul hu)).contDiffAt)
    _ v hv horth a ha

end OAI.Analysis.PDE.Green
end
end WrapFile0668

noncomputable section WrapFile0669
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) u v p x = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) : ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_second_green_cell_localized c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hreg hzero hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_second_green_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q) u v p x = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_localized e c a b hab hA
    (fun _ => OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hreg hzero hface
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pencil_second_green_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_localized e c a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hreg _ hface
  intro x hx
  rcases hboundary x hx with ⟨hz, hc⟩ | hz
  · apply secondGreenFlux_tangent_local OAI.Analysis.PDE.Dirichlet.coordinateVector _ hr (hu.of_le (by norm_num)) x hx hz
    rw [realCoefficients_quadratic]
    exact boundary_pencil_normal_cofactor_zero_local e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t x hx hz hc
  · have hf := (secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v x hz).self_of_nhds
    simp only [hf, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_pencil_variation_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∫ t in (0 : ℝ)..1, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hgreen (t : ℝ) := pencil_second_green_localized e c a b hab hr hu hB
    (hv.of_le (by norm_num)) t hreg hboundary (hface t)
  simp_rw [quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he

end OAI.Analysis.PDE.Green
end
end WrapFile0669

noncomputable section WrapFile0670
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_zero_direction (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : OAI.OLinearAlgebra.Moore.mooreDifferential n A 0 = 0 :=
  (OAI.OLinearAlgebra.Moore.mooreDifferentialLinear n A).map_zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_energy_weak_time_laplacian_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * spatialPencilEnergyDensity e B u x) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) *
      (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  have hv := determinant_pencil_variation_localized e c a b hab hr hu hB htest
    hreg hboundary hface
  rw [← hv]
  apply setIntegral_congr_fun ((isClosed_Icc.preimage
    (euclideanCoordinates c).continuous).measurableSet.inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  dsimp only
  unfold spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  by_cases hΔ : Laplacian.laplacian η (timeProjection n s x) = 0
  · rw [quaternionHessian_time_only e he (hη.of_le (by norm_num)), hΔ, zero_smul,
      mooreDifferential_zero_direction]
    ring
  · rw [mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx hΔ t ht')]
    ring

end OAI.Analysis.PDE.Green
end
end WrapFile0670

noncomputable section WrapFile0681
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fiberSection {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    {k : ℕ∞ω} (hf : ContDiff ℝ k f) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) :
    ContDiff ℝ k (fun y => f (fiberEmbedding n s z y)) :=
  hf.comp ((contDiff_fiberEmbedding n s k).comp (contDiff_const.prodMk contDiff_id))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinantSegmentEnergy_fiber_eq {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) :
    OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
      (fun y => B (fiberEmbedding n s z y)) (fun y => u (fiberEmbedding n s z y)) =
    ∫ y in V, spatialPencilEnergyDensity e B u (fiberEmbedding n s z y) := by
  rw [OAI.Analysis.PDE.Energy.determinantSegmentEnergy_eq_potential_integral e V
    (contDiff_fiberSection hB z) (contDiff_fiberSection hu z)]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold spatialPencilEnergyDensity
  apply congrArg (fun v : ℝ => u (fiberEmbedding n s z y) * v)
  apply intervalIntegral.integral_congr
  intro t ht
  have hseg : ContDiff ℝ 2 (fun x => B x + t * u x) :=
    hB.add (contDiff_const.mul hu)
  have h := quaternionHessian_fiberEmbedding e hseg z y
  simpa only [smul_eq_mul] using congrArg (OAI.OLinearAlgebra.Moore.mooreDet n) h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setFiberCombinedEnergy_eq_spatial {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} {V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (hV : Bornology.IsBounded V)
    (hfiber : (fiberEmbedding n s z) ⁻¹' S = V)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    setFiberCombinedEnergy e lam S A B u z =
      (∫ y in V, (-u (fiberEmbedding n s z y)) * (A (fiberEmbedding n s z y) 0 0).re) +
      OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
        (fun y => B (fiberEmbedding n s z y)) (fun y => u (fiberEmbedding n s z y)) / lam := by
  have hf : Continuous (fiberEmbedding n s z) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have hm : IntegrableOn (fun y => (-u (fiberEmbedding n s z y)) *
      (A (fiberEmbedding n s z y) 0 0).re) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((hu.continuous.comp hf).neg.mul ((continuous_current_mass hA).comp hf))
  have he : IntegrableOn (fun y =>
      spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((continuous_spatialPencilEnergyDensity e hB hu).comp hf)
  unfold setFiberCombinedEnergy combinedEnergyDensity
  rw [hfiber, integral_add hm (he.const_mul _), integral_const_mul,
    determinantSegmentEnergy_fiber_eq e V (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) z]
  ring

end OAI.Analysis.PDE.Green
end
end WrapFile0681

noncomputable section WrapFile0686
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setFiberCombinedEnergy_comparison_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0})
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrne : ∀ y ∈ euclideanCoordinates c ⁻¹' Icc a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleCellFaces c a b r (fun p y => u (fiberEmbedding (n + 2) s z y) *
      realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (fiberEmbedding (n + 2) s z y) + u (fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      u (fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (fiberEmbedding (n + 2) s z y) + u (fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (fiberEmbedding (n + 2) s z y) + u (fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (fiberEmbedding (n + 2) s z y)) * (A (fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ setFiberCombinedEnergy e lam S A B u z ∧
      setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0}) ⊆ _)
  have h := OAI.Analysis.PDE.Energy.normalized_determinant_energy_comparison_cell e c a b hab
    (contDiff_fiberSection hB z) (contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, setFiberCombinedEnergy_eq_spatial e lam z hb hfiber hA hB hu]
  exact h

end OAI.Analysis.PDE.Green
end
end WrapFile0686

noncomputable section WrapFile0687
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cofactor_firstFlux_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hψ : ∀ x, ψ (x + w) = ψ x) (hu : ∀ x, u (x + w) = u x)
    (p : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    u (x + w) * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
        u p (x + w) =
      u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
        u p x := by
  simp only [realFlux, hu, quaternionHessian_periodic_add e ψ w hψ,
    fderiv_periodic_add u w hu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_combined_energy_comparison {n : ℕ}
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (fiberEmbedding (n + 2) 3 z (y + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      B (fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (fiberEmbedding (n + 2) 3 z (y + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      u (fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z)
        (physicalSpatialProjection (n + 1) y) = 0 → u (fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      u (fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (A (fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in physicalSpatialFiber (n + 1) a (energyComplexTime z),
      (-u (fiberEmbedding (n + 2) 3 z y)) * (A (fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := setFiberCombinedEnergy e lam (physicalEnergyCell (n + 1) a) A B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    exists_physical_spatial_defining (n + 1) a (energyComplexTime z) ha ht ht'
  let r := fun y => R (physicalSpatialProjection (n + 1) y)
  let cp := physicalOptionCoordinates c
  let lo := physicalBoxLower cp
  let hi := physicalBoxUpper cp
  have hcell := physicalSpatialFiber_eq_cell c a (energyComplexTime z) ha ht ht' hneg
  have hfiber : (fiberEmbedding (n + 2) 3 z) ⁻¹' physicalEnergyCell (n + 1) a =
      (euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {y | r y < 0} :=
    (physicalEnergyCell_fiber (n + 1) a z).trans hcell
  have hface : CompatibleCellFaces c lo hi r (fun p y => u (fiberEmbedding (n + 2) 3 z y) *
      realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_cell_compatible_faces c R hbound
    intro p j y
    exact cofactor_firstFlux_periodic_add e
      (fun y => B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y))
      (fun y => u (fiberEmbedding (n + 2) 3 z y)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have h := setFiberCombinedEnergy_comparison_cell e lam hlam c lo hi
    (physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (physicalSpatialProjection (n + 1)).contDiff) hfiber
    hA hB hu (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at h ⊢
  rw [physicalEnergyCell_fiber] at h
  refine ⟨?_, h⟩
  apply le_trans (mul_nonneg (by positivity) ?_) h.1
  have hS : MeasurableSet (physicalSpatialFiber (n + 1) a (energyComplexTime z)) :=
    (measurableSet_Icc.prod (isOpen_physical_fiber a (energyComplexTime z) ha ht).measurableSet).preimage
      (physicalSpatialEquiv (n + 1)).measurable
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.OLinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)

end OAI.Analysis.PDE.Green
end
end WrapFile0687

noncomputable section WrapFile0685
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Green Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setFiberCombinedEnergy_comparison_lattice {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanLatticeCell c L a b) ∩ {y | r y < 0})
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrne : ∀ y ∈ euclideanLatticeCell c L a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ∧
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}) ⊆ _)
  have h := normalized_determinant_energy_comparison_lattice e c L a b hab
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hB z) (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, OAI.Analysis.PDE.Green.setFiberCombinedEnergy_eq_spatial e lam z hb hfiber hA hB hu]
  exact h

end OAI.Analysis.PDE.Concentration
end
end WrapFile0685

noncomputable section WrapFile1822
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_family_limit_C2 {m : ℕ} (hm : 3 ≤ m) {α ρ δ₀ M : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hδ₀ : 0 < δ₀) (hM : 0 ≤ M)
    (A : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ∀ h, ‖A h‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin m))
    (hAlim : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) (𝓝 0) (𝓝 1))
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ∀ h, h ≠ 0 → |h| < δ₀ → ContDiff ℝ 2 (u h))
    (U : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (F : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hU : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (U h) x = u h x)
    (hV : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (V h) x = fderiv ℝ (u h) x)
    {N₀ N₁ Nf : ℝ} (hUN : ∀ h, h ≠ 0 → |h| < δ₀ → ‖U h‖ ≤ N₀)
    (hVN : ∀ h, h ≠ 0 → |h| < δ₀ → ‖V h‖ ≤ N₁)
    (hFN : ∀ h, h ≠ 0 → |h| < δ₀ → ‖F h‖ ≤ Nf)
    (hPD : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x).PosDef)
    (heq : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x ∈ ball x₀ ρ,
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F h) x)
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : ∀ x, Tendsto (fun h => u h x) (𝓝[≠] 0) (𝓝 (w x))) :
    ContDiffAt ℝ 2 w x₀ := by
  classical
  let K := 2 * ((m : ℝ) * m) * ‖OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 2‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨ε, hε, hεK⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 2 by norm_num) K
  obtain ⟨r, hr, hrρ, δ, hδ, hb⟩ := exists_uniform_small_localized_family
    hα hα1 hε (show 0 < ρ / 4 by positivity) hM A 1 x₀ hA hAlim
  let d := min δ δ₀
  have hd : 0 < d := lt_min hδ hδ₀
  let t : ℕ → ℝ := fun k => (d / 2) * (1 / ((k : ℝ) + 1))
  have htpos (k) : 0 < t k := by dsimp only [t]; positivity
  have htne (k) : t k ≠ 0 := ne_of_gt (htpos k)
  have htsmall (k) : |t k| < d := by
    rw [abs_of_pos (htpos k)]
    have hone : 1 / ((k : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [one_mul]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hh := mul_le_mul_of_nonneg_left hone (show 0 ≤ d / 2 by positivity)
    dsimp only [t]
    nlinarith only [hh, hd]
  have htδ (k) : |t k| < δ := (htsmall k).trans_le (min_le_left _ _)
  have htδ₀ (k) : |t k| < δ₀ := (htsmall k).trans_le (min_le_right _ _)
  have htlim : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun k => ?_)⟩
    · simpa only [mul_zero] using (tendsto_const_nhds (x := d / 2)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simpa only [mem_compl_iff, mem_singleton_iff] using htne k
  choose B hBval hBnorm hBs using fun k => hb (t k) (htδ k)
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + r • y
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ ≤ 2) : φ y ∈ ball x₀ ρ := by
    change ‖x₀ + r • y - x₀‖ < ρ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hy hr.le).trans_lt (by linarith only [hrρ, hρ])
  have hBhalf (k) : 2 * ((m : ℝ) * m * ‖B k‖) * ‖OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 2‖ ≤ 1 / 2 := by
    calc
      _ = K * ‖B k‖ := by dsimp only [K]; ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_left (hBnorm k).le hK
      _ ≤ 1 / 2 := hεK.le
  have hBPD (k) (y : EuclideanSpace ℝ (Fin m)) : (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) y).PosDef := by
    rw [hBval k y]
    apply OAI.Analysis.PDE.Schauder.posDef_identity_cutoff _ (OAI.Analysis.PDE.Schauder.radialCutoff_nonneg 1 y) (OAI.Analysis.PDE.Schauder.radialCutoff_le_one 1 y)
    intro hy
    apply hPD (t k) (htne k) (htδ₀ k) _ (hnear y ?_)
    by_contra hh
    exact hy (OAI.Analysis.PDE.Schauder.radialCutoff_zero zero_lt_one (by linarith only [lt_of_not_ge hh]))
  let χ : EuclideanSpace ℝ (Fin m) → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4)
  have hχ : ContDiff ℝ 3 χ := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by simp)
  have hχc : HasCompactSupport χ := OAI.Analysis.PDE.Schauder.hasCompactSupport_radialCutoff (by norm_num)
  have hχnorm (y) (hy : y ∈ Function.support χ) : ‖y‖ ≤ 1 / 2 := by
    change χ y ≠ 0 at hy
    by_contra hh
    exact hy (OAI.Analysis.PDE.Schauder.radialCutoff_zero (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith only [lt_of_not_ge hh]))
  have hχR : tsupport χ ⊆ closedBall 0 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    simp only [mem_closedBall, dist_zero_right]
    linarith only [hχnorm y hy]
  let u' := fun k y => u (t k) (φ y)
  let U' := fun k => OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (U (t k)) x₀ r
  let V' := fun k => r • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (V (t k)) x₀ r
  let F' := fun k => r ^ 2 • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (F (t k)) x₀ r
  have hu' (k) : ContDiff ℝ 2 (u' k) :=
    (hu (t k) (htne k) (htδ₀ k)).comp (contDiff_const.add (contDiff_id.const_smul r))
  have hU' (k) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (U' k) x = u' k x := hU (t k) (htne k) (htδ₀ k) (φ x)
  have hV' (k) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (V' k) x = fderiv ℝ (u' k) x := by
    change r • OAI.Analysis.Normed.Function.Holder.HolderMap.value (V (t k)) (φ x) = _
    rw [hV (t k) (htne k) (htδ₀ k)]
    exact (fderiv_dilation _ ((hu (t k) (htne k) (htδ₀ k)).differentiable (by norm_num)) x₀ x r).symm
  have hUN' (k) : ‖U' k‖ ≤ (1 + |r| ^ α) * N₀ :=
    (norm_holderAffinePullback_le hα.le _ x₀ r).trans
      (mul_le_mul_of_nonneg_left (hUN (t k) (htne k) (htδ₀ k)) (by positivity))
  have hVN' (k) : ‖V' k‖ ≤ |r| * ((1 + |r| ^ α) * N₁) := by
    change ‖r • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (V (t k)) x₀ r‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_holderAffinePullback_le hα.le _ x₀ r).trans
      (mul_le_mul_of_nonneg_left (hVN (t k) (htne k) (htδ₀ k)) (by positivity))) (abs_nonneg r)
  have hFN' (k) : ‖F' k‖ ≤ |r ^ 2| * ((1 + |r| ^ α) * Nf) := by
    change ‖r ^ 2 • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (F (t k)) x₀ r‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_holderAffinePullback_le hα.le _ x₀ r).trans
      (mul_le_mul_of_nonneg_left (hFN (t k) (htne k) (htδ₀ k)) (by positivity))) (abs_nonneg _)
  have heq' (k) (y) (hy : y ∈ Function.support χ) :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun z => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) z) (u' k) y = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F' k) y := by
    have hBid : 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) y = OAI.Analysis.Normed.Function.Holder.HolderMap.value (A (t k)) (φ y) := by
      rw [hBval k y, OAI.Analysis.PDE.Schauder.radialCutoff_one zero_lt_one (by linarith only [hχnorm y hy]), one_smul, sub_sub_cancel]
    calc
      _ = OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun z => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A (t k)) (φ z)) (u' k) y := by
        exact congrArg (fun D : Matrix (Fin m) (Fin m) ℝ => ∑ i, ∑ j,
          D i j * fderiv ℝ (fderiv ℝ (u' k)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hBid
      _ = r ^ 2 * OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A (t k))) (u (t k)) (φ y) :=
        OAI.Analysis.PDE.Schauder.nondivergence_dilate _ _ (hu (t k) (htne k) (htδ₀ k)) x₀ y r
      _ = r ^ 2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value (F (t k)) (φ y) := by
        rw [heq (t k) (htne k) (htδ₀ k) _ (hnear y (by linarith only [hχnorm y hy]))]
      _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F' k) y := rfl
  have hc := cutoff_limit_C2_of_uniform_equations hm hα hα1 u' hu' U' V' hU' hV' B F'
    hBs hBhalf hBPD (fun k => (hBnorm k).le) hFN' hUN' hVN' χ hχ hχc hχR heq'
    (fun y => w (φ y)) (fun y => (hw (φ y)).comp htlim)
  exact contDiffAt_of_dilated_cutoff w x₀ hr hc

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1822

noncomputable section WrapFile1823
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance ellipticLimitMatrixMapNormedGroup (m : ℕ) :
    NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem elliptic_family_limit_C2 {m : ℕ} (hm : 3 ≤ m) {α ρ δ M : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (A : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ∀ h, ‖A h‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin m))
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (hA₀ : A₀.PosDef)
    (hAlim : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) (𝓝 0) (𝓝 A₀))
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ∀ h, h ≠ 0 → |h| < δ → ContDiff ℝ 2 (u h))
    (U : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (F : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hU : ∀ h, h ≠ 0 → |h| < δ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (U h) x = u h x)
    (hV : ∀ h, h ≠ 0 → |h| < δ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (V h) x = fderiv ℝ (u h) x)
    {N₀ N₁ Nf : ℝ} (hUN : ∀ h, h ≠ 0 → |h| < δ → ‖U h‖ ≤ N₀)
    (hVN : ∀ h, h ≠ 0 → |h| < δ → ‖V h‖ ≤ N₁)
    (hFN : ∀ h, h ≠ 0 → |h| < δ → ‖F h‖ ≤ Nf)
    (hPD : ∀ h, h ≠ 0 → |h| < δ → ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x).PosDef)
    (heq : ∀ h, h ≠ 0 → |h| < δ → ∀ x ∈ ball x₀ ρ,
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F h) x)
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : ∀ x, Tendsto (fun h => u h x) (𝓝[≠] 0) (𝓝 (w x))) :
    ContDiffAt ℝ 2 w x₀ := by
  obtain ⟨L, P, Q, hP, hQ, hPQ, hQP, hQA⟩ := OAI.Analysis.PDE.Schauder.exists_normalization_matrices A₀ hA₀
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + L y
  let ρ' := ρ / (‖L.toContinuousLinearMap‖ + 1)
  have hρ' : 0 < ρ' := div_pos hρ (by positivity)
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ ball 0 ρ') : φ y ∈ ball x₀ ρ := by
    have hy' : ‖y‖ < ρ' := by simpa only [mem_ball, dist_zero_right] using hy
    change ‖x₀ + L y - x₀‖ < ρ
    rw [add_sub_cancel_left]
    calc
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖y‖ := L.toContinuousLinearMap.le_opNorm y
      _ ≤ (‖L.toContinuousLinearMap‖ + 1) * ‖y‖ := by nlinarith only [norm_nonneg y]
      _ < (‖L.toContinuousLinearMap‖ + 1) * ρ' := mul_lt_mul_of_pos_left hy' (by positivity)
      _ = ρ := by dsimp only [ρ']; field_simp
  let c := 1 + ‖L.toContinuousLinearMap‖ ^ α
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let T := OAI.Analysis.PDE.Schauder.matrixCongruenceCLM Q
  let J : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip L.toContinuousLinearMap
  let A' := fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM T (OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (A h) x₀ L.toContinuousLinearMap)
  let U' := fun h => OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (U h) x₀ L.toContinuousLinearMap
  let V' := fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM J (OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (V h) x₀ L.toContinuousLinearMap)
  let F' := fun h => OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (F h) x₀ L.toContinuousLinearMap
  let u' := fun h y => u h (φ y)
  have hA' (h) : ‖A' h‖ ≤ ‖T‖ * (c * M) := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le T _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
    exact (norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
      (mul_le_mul_of_nonneg_left (hA h) hc)
  have hAlim' : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h) 0) (𝓝 0) (𝓝 1) := by
    have ht := T.continuous.continuousAt.tendsto.comp hAlim
    have he (h) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h) 0 = T (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) := by
      change T (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) (x₀ + L 0)) = _
      rw [map_zero, add_zero]
    simp_rw [he]
    have hT : T A₀ = 1 := hQA
    simpa only [Function.comp_def, hT] using ht
  have hU' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (U' h) y = u' h y :=
    hU h hh hd (φ y)
  have hV' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (V' h) y = fderiv ℝ (u' h) y := by
    change (OAI.Analysis.Normed.Function.Holder.HolderMap.value (V h) (φ y)).comp L.toContinuousLinearMap = _
    rw [hV h hh hd]
    simpa only [φ, u'] using!
      (fderiv_linearAffine _ ((hu h hh hd).differentiable (by norm_num)) x₀ y L.toContinuousLinearMap).symm
  have hUN' (h) (hh : h ≠ 0) (hd : |h| < δ) : ‖U' h‖ ≤ c * N₀ :=
    (norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
      (mul_le_mul_of_nonneg_left (hUN h hh hd) hc)
  have hVN' (h) (hh : h ≠ 0) (hd : |h| < δ) : ‖V' h‖ ≤ ‖J‖ * (c * N₁) := by
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le J _).trans (mul_le_mul_of_nonneg_left
      ((norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
        (mul_le_mul_of_nonneg_left (hVN h hh hd) hc)) (norm_nonneg J))
  have hFN' (h) (hh : h ≠ 0) (hd : |h| < δ) : ‖F' h‖ ≤ c * Nf :=
    (norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
      (mul_le_mul_of_nonneg_left (hFN h hh hd) hc)
  have hPD' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) (hy : y ∈ ball 0 ρ') :
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h) y).PosDef :=
    OAI.Analysis.PDE.Schauder.posDef_congruence_of_inverse P Q _ hPQ hQP (hPD h hh hd _ (hnear y hy))
  have heq' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) (hy : y ∈ ball 0 ρ') :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h)) (u' h) y = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F' h) y := by
    have ht := OAI.Analysis.PDE.Schauder.nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) (hu h hh hd) P Q hPQ x₀ y
    have htransport : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h)) (u' h) y =
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) (φ y) := by
      simpa only [hP] using! ht
    rw [htransport]
    exact heq h hh hd _ (hnear y hy)
  have hreg := normalized_family_limit_C2 hm hα hα1 hρ' hδ
    (mul_nonneg (norm_nonneg T) (mul_nonneg hc hM)) A' hA' 0 hAlim'
    u' (fun h hh hd => (hu h hh hd).comp (contDiff_const.add L.contDiff))
    U' V' F' hU' hV' hUN' hVN' hFN' hPD' heq' (fun y => w (φ y)) (fun y => hw (φ y))
  exact contDiffAt_of_linearAffine w x₀ L hreg

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1823

noncomputable section WrapFile1828
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalHessianGroup (m : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalHessianSpace (m : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalMatrixDGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearDirectionalMatrixDSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_directional_C2At {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ContDiff ℝ 1 (OAI.Analysis.Normed.Function.Holder.HolderMap.value A))
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) α)
    (hDA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 1 f)
    (V D : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (OAI.Analysis.PDE.Schauder.EuclideanHessian m) α)
    (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ f x)
    (hH : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    (hPDE : ∀ x ∈ Ω, OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = f x)
    (hPD : ∀ x ∈ Ω, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (v x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ ∈ Ω) :
    ContDiffAt ℝ 2 (fun x => fderiv ℝ u x v) x₀ := by
  classical
  let B := fun x => (1 : Matrix (Fin m) (Fin m) ℝ) - OAI.Analysis.Normed.Function.Holder.HolderMap.value A x
  have hB : ContDiff ℝ 1 B := contDiff_const.sub hA
  have hDB (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (-DA) x = fderiv ℝ B x := by
    change -OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = _
    rw [hDA x]
    exact ((hA.differentiable one_ne_zero x).hasFDerivAt.const_sub 1).fderiv.symm
  have hBA (x) : (1 : Matrix (Fin m) (Fin m) ℝ) - B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x := sub_sub_cancel _ _
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let ρ := R / 2
  let δ := R / (2 * (‖v‖ + 1))
  have hρ : 0 < ρ := half_pos hR
  have hδ : 0 < δ := div_pos hR (by positivity)
  have hinside (x) (hx : x ∈ ball x₀ ρ) : x ∈ Ω :=
    hRΩ (ball_subset_ball (by dsimp only [ρ]; linarith only [hR]) hx)
  have hshift (h : ℝ) (hh : |h| < δ) (x) (hx : x ∈ ball x₀ ρ) : x + h • v ∈ Ω := by
    apply hRΩ
    have hdist : dist x x₀ < R / 2 := hx
    have hb : |h| * (‖v‖ + 1) < R / 2 := by
      have ht := mul_lt_mul_of_pos_right hh (show 0 < ‖v‖ + 1 by positivity)
      have he : δ * (‖v‖ + 1) = R / 2 := by dsimp only [δ]; field_simp
      rwa [he] at ht
    change dist (x + h • v) x₀ < R
    calc
      _ ≤ dist (x + h • v) x + dist x x₀ := dist_triangle _ _ _
      _ = |h| * ‖v‖ + dist x x₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ < R := by nlinarith only [hb, hdist, abs_nonneg h]
  let Uₕ (h : ℝ) := if hh : h = 0 then (0 : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    else OAI.Analysis.PDE.Schauder.differenceHolder hα.le u (hu.of_le (by norm_num)) V hV v hh
  let Vₕ (h : ℝ) := if hh : h = 0 then (0 : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    else OAI.Analysis.PDE.Schauder.differenceHolder hα.le (fderiv ℝ u) (hu.fderiv_right (m := 1) (by norm_num)) H hH v hh
  let Fₕ (h : ℝ) := if hh : h = 0 then (0 : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    else OAI.Analysis.PDE.Schauder.differenceEquationForcing hα.le B hB (-DA) hDB f hf D hD H v hh
  have hUv (h) (hh : h ≠ 0) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (Uₕ h) x = OAI.Analysis.PDE.Weak.differenceQuotient v h u x := by
    simp only [Uₕ, dite_eq_right hh, OAI.Analysis.PDE.Schauder.differenceHolder_value]
  have hVv (h) (hh : h ≠ 0) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (Vₕ h) x = fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x := by
    simp only [Vₕ, dite_eq_right hh, OAI.Analysis.PDE.Schauder.differenceHolder_value]
    exact (OAI.Analysis.PDE.Schauder.fderiv_differenceQuotient u (hu.differentiable (by norm_num)) v h x).symm
  apply elliptic_family_limit_C2 hm hα hα1 hρ hδ (norm_nonneg A) (fun _ => A)
    (fun _ => le_rfl) x₀ (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) (hPD x₀ hx₀) tendsto_const_nhds
    (fun h => OAI.Analysis.PDE.Weak.differenceQuotient v h u) (fun h _ _ => OAI.Analysis.PDE.Schauder.contDiff_differenceQuotient u hu v h)
    Uₕ Vₕ Fₕ (fun h hh _ => hUv h hh) (fun h hh _ => hVv h hh)
    (N₀ := ‖V‖ * ‖v‖) (N₁ := ‖H‖ * ‖v‖)
    (Nf := (‖D‖ + 2 * ((m : ℝ) * m) * ‖-DA‖ * ‖H‖) * ‖v‖)
  · intro h hh _
    simp only [Uₕ, dite_eq_right hh]
    exact OAI.Analysis.PDE.Schauder.norm_differenceHolder_le hα.le u _ V hV v hh
  · intro h hh _
    simp only [Vₕ, dite_eq_right hh]
    exact OAI.Analysis.PDE.Schauder.norm_differenceHolder_le hα.le (fderiv ℝ u) _ H hH v hh
  · intro h hh _
    simp only [Fₕ, dite_eq_right hh]
    exact OAI.Analysis.PDE.Schauder.norm_differenceEquationForcing_le hα.le B hB (-DA) hDB f hf D hD H v hh
  · intro h hh hd x hx
    exact hPD x (hinside x hx)
  · intro h hh hd x hx
    simp only [Fₕ, dite_eq_right hh]
    change OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h f x + OAI.Analysis.PDE.Schauder.matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value H (x + h • v))
    rw [hH]
    have he₀ := hPDE x (hinside x hx)
    have he₁ := hPDE (x + h • v) (hshift h hd x hx)
    simpa only [hBA] using OAI.Analysis.PDE.Schauder.nondivergence_differenceQuotient B u f hu v h x
      (by simpa only [hBA] using he₀) (by simpa only [hBA] using he₁)
  · intro x
    exact OAI.Analysis.PDE.Schauder.tendsto_differenceQuotient u v x (hu.differentiable (by norm_num) x)

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1828

noncomputable section WrapFile1829
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearBootstrapFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearBootstrapFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearBootstrapHessianGroup (m : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearBootstrapHessianSpace (m : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearBootstrapMatrixDGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearBootstrapMatrixDSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_C3On {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ContDiff ℝ 1 (OAI.Analysis.Normed.Function.Holder.HolderMap.value A))
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) α)
    (hDA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 1 f)
    (V D : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (OAI.Analysis.PDE.Schauder.EuclideanHessian m) α)
    (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ f x)
    (hH : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    (hPDE : ∀ x ∈ Ω, OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = f x)
    (hPD : ∀ x ∈ Ω, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef) : ContDiffOn ℝ 3 u Ω := by
  change ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) u Ω
  apply contDiffOn_succ_of_fderiv_apply (hu.differentiable (by norm_num)).differentiableOn
    (by intro he; norm_num at he)
  intro v
  have hh : ContDiffOn ℝ 2 (fun x => fderiv ℝ u x v) Ω := by
    intro x hx
    exact (linear_directional_C2At hm hα hα1 A hA DA hDA u f hu hf V D H hV hD hH
      hΩ hPDE hPD v x hx).contDiffWithinAt
  apply hh.congr
  intro x hx
  rw [fderivWithin_of_isOpen hΩ hx]

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1829

noncomputable section WrapFile1832
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasLocalHolderBound {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]
    (α : ℝ) (f : X → F) (x₀ : X) : Prop :=
  ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
    ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localHolderBound_of_C1At
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : HasLocalHolderBound α f x₀ := by
  obtain ⟨H, heq⟩ := exists_C1_holder_germ f x₀ hf hα hα1
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp heq
  refine ⟨r, hr, ‖H‖ + 1, by positivity, ?_⟩
  intro x hx y hy
  rw [← hh hx, ← hh hy]
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localLinearFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localLinearFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localLinearHessianGroup (m : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localLinearHessianSpace (m : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localLinearMatrixDGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localLinearMatrixDSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_C3At_of_local_holder {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (hA : ContDiffAt ℝ 1 A x₀) (hu : ContDiffAt ℝ 2 u x₀) (hf : ContDiffAt ℝ 1 f x₀)
    (hDA : HasLocalHolderBound α (fderiv ℝ A) x₀)
    (hHu : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ u)) x₀)
    (hDf : HasLocalHolderBound α (fderiv ℝ f) x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x) :
    ContDiffAt ℝ 3 u x₀ := by
  obtain ⟨rA, hrA, CA, hCA, hhA⟩ := hDA
  obtain ⟨ru, hru, Cu, hCu, hhu⟩ := hHu
  obtain ⟨rf, hrf, Cf, hCf, hhf⟩ := hDf
  obtain ⟨gA, hgA, _, heA, VA, DA, hVA, hDVA⟩ :=
    exists_C1_holder_extension A x₀ hA hrA hα.le hα1.le hCA.le hhA
  obtain ⟨gu, hgu, _, heu, Vu, Hu, hVu, hHu⟩ :=
    exists_C2_holder_extension u x₀ hu hru hα.le hα1.le hCu.le hhu
  obtain ⟨gf, hgf, _, hef, Vf, Df, hVf, hDf⟩ :=
    exists_C1_holder_extension f x₀ hf hrf hα.le hα1.le hCf.le hhf
  have hVAfun : (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value VA x) = gA := funext hVA
  have hVAc : ContDiff ℝ 1 (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA) := by
    change ContDiff ℝ 1 (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value VA x)
    rw [hVAfun]
    exact hgA
  have hDAc (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA) x := by
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value VA y) x
    rw [hVAfun]
    exact hDVA x
  have hevent : ∀ᶠ x in 𝓝 x₀, gA x = A x ∧ gf x = f x ∧
      fderiv ℝ (fderiv ℝ gu) x = fderiv ℝ (fderiv ℝ u) x ∧
      (A x).PosDef ∧ OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x := by
    filter_upwards [heA, hef, (heu.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ), hPD, hPDE]
      with x ha hf hu hp hq
    exact ⟨ha, hf, hu, hp, hq⟩
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hevent
  have hp (x) (hx : x ∈ ball x₀ r) : (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA x).PosDef := by
    rw [hVA x, (hh hx).1]
    exact (hh hx).2.2.2.1
  have hq (x) (hx : x ∈ ball x₀ r) : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA) gu x = gf x := by
    unfold OAI.Analysis.PDE.Schauder.nondivergenceOperator
    rw [hVA x, (hh hx).1, (hh hx).2.2.1, (hh hx).2.1]
    exact (hh hx).2.2.2.2
  have hc := linear_C3On hm hα hα1 VA hVAc DA hDAc gu gf hgu hgf
    Vu Df Hu hVu hDf hHu isOpen_ball hq hp
  exact ((hc x₀ (mem_ball_self hr)).contDiffAt (ball_mem_nhds x₀ hr)).congr_of_eventuallyEq heu.symm

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1832

noncomputable section WrapFile1833
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasLocalHolderBound.congr {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {α : ℝ} {f g : E → F} {x₀ : E}
    (hf : HasLocalHolderBound α f x₀) (hfg : f =ᶠ[𝓝 x₀] g) :
    HasLocalHolderBound α g x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp hfg
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  rw [← he (lt_of_lt_of_le hx' (min_le_right _ _)),
    ← he (lt_of_lt_of_le hy' (min_le_right _ _))]
  exact hh x (lt_of_lt_of_le hx' (min_le_left _ _)) y
    (lt_of_lt_of_le hy' (min_le_left _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasLocalHolderBound.comp_isometry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    {α : ℝ} {f : F → G} (L : E ≃ₗᵢ[ℝ] F) (x₀ : E)
    (hf : HasLocalHolderBound α f (L x₀)) :
    HasLocalHolderBound α (f ∘ L) x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  refine ⟨r, hr, C, hC, ?_⟩
  intro x hx y hy
  have h := hh (L x) (by simpa only [mem_ball, L.dist_map] using hx)
    (L y) (by simpa only [mem_ball, L.dist_map] using hy)
  simpa only [Function.comp_apply, ← dist_eq_norm, L.dist_map] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasLocalHolderBound.map_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ} {f : E → F} {x₀ : E} (hf : HasLocalHolderBound α f x₀)
    (L : F →L[ℝ] G) : HasLocalHolderBound α (L ∘ f) x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  refine ⟨r, hr, (‖L‖ + 1) * C, mul_pos (by positivity) hC, ?_⟩
  intro x hx y hy
  change ‖L (f x) - L (f y)‖ ≤ _
  rw [← map_sub]
  calc
    ‖L (f x - f y)‖ ≤ ‖L‖ * ‖f x - f y‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left (hh x hx y hy) (norm_nonneg _)
    _ ≤ (‖L‖ + 1) * C * ‖x - y‖ ^ α := by
      have : 0 ≤ C * ‖x - y‖ ^ α := mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)
      nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localHolderBound_fderiv_linear_composition {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α : ℝ} (L : E ≃ₗᵢ[ℝ] F) (P : G →L[ℝ] H) (f : F → G)
    (hf : ContDiff ℝ 1 f) (x₀ : E)
    (hDf : HasLocalHolderBound α (fderiv ℝ f) (L x₀)) :
    HasLocalHolderBound α (fderiv ℝ (P ∘ f ∘ L)) x₀ := by
  let J : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ E G H P).comp
      ((ContinuousLinearMap.compL ℝ E F G).flip L.toContinuousLinearEquiv.toContinuousLinearMap)
  apply ((hDf.comp_isometry L x₀).map_clm J).congr
  filter_upwards [] with x
  change P.comp ((fderiv ℝ f (L x)).comp L.toContinuousLinearEquiv.toContinuousLinearMap) = _
  exact ((P.hasFDerivAt.comp x ((hf.differentiable one_ne_zero (L x)).hasFDerivAt.comp x
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv).symm

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1833

noncomputable section WrapFile1834
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance indexedLinearFirstGroup (I : Type*) [Fintype I] :
    NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance indexedLinearFirstSpace (I : Type*) [Fintype I] :
    NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance indexedLinearSecondGroup (I : Type*) [Fintype I] :
    NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance indexedLinearSecondSpace (I : Type*) [Fintype I] :
    NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance indexedLinearMatrixDGroup (I : Type*) [Fintype I] :
    NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] (I → I → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance indexedLinearMatrixDSpace (I : Type*) [Fintype I] :
    NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] (I → I → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_linear_C3At {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : I ≃ Fin m) (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u f : EuclideanSpace ℝ I → ℝ)
    (x₀ : EuclideanSpace ℝ I) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u)
    (hf : ContDiff ℝ 1 f)
    (hDA : HasLocalHolderBound α (fderiv ℝ A) x₀)
    (hHu : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ u)) x₀)
    (hDf : HasLocalHolderBound α (fderiv ℝ f) x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A u x = f x) :
    ContDiffAt ℝ 3 u x₀ := by
  let L := OAI.Analysis.PDE.Dirichlet.coordinateReindex e.symm
  let P := OAI.Analysis.PDE.Dirichlet.coordinateReindex e
  let y₀ := P x₀
  have hLx : L y₀ = x₀ := OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x₀
  let B := fun y => OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm (A (L y))
  let v := u ∘ L
  let g := f ∘ L
  have hB : ContDiff ℝ 1 B := (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm).contDiff.comp (hA.comp L.contDiff)
  have hv : ContDiff ℝ 2 v := hu.comp L.contDiff
  have hg : ContDiff ℝ 1 g := hf.comp L.contDiff
  have hDB : HasLocalHolderBound α (fderiv ℝ B) y₀ := by
    exact localHolderBound_fderiv_linear_composition L (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm) A hA y₀
      (hLx ▸ hDA)
  have hDg : HasLocalHolderBound α (fderiv ℝ g) y₀ := by
    exact localHolderBound_fderiv_linear_composition L (ContinuousLinearMap.id ℝ ℝ) f hf y₀
      (hLx ▸ hDf)
  have hHv : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ v)) y₀ := by
    obtain ⟨r, hr, C, hC, hh⟩ := hHu
    refine ⟨r, hr, C, hC, ?_⟩
    intro x hx y hy
    have hx' : L x ∈ ball x₀ r := by simpa only [mem_ball, ← hLx, L.dist_map] using hx
    have hy' : L y ∈ ball x₀ r := by simpa only [mem_ball, ← hLx, L.dist_map] using hy
    have hb := OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
      (fderiv ℝ (fderiv ℝ u) (L x) - fderiv ℝ (fderiv ℝ u) (L y)) (by
        intro a b
        simp only [sub_apply]
        apply congrArg₂ (· - ·)
        · exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L.toContinuousLinearEquiv.toContinuousLinearMap x a b
        · exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L.toContinuousLinearEquiv.toContinuousLinearMap y a b)
    apply hb.trans
    simpa only [← dist_eq_norm, L.dist_map] using hh (L x) hx' (L y) hy'
  have ht : Tendsto L (𝓝 y₀) (𝓝 x₀) := by simpa only [hLx] using L.continuous.tendsto y₀
  have hBP : ∀ᶠ y in 𝓝 y₀, (B y).PosDef := by
    filter_upwards [ht.eventually hPD] with y hy
    exact OAI.Analysis.PDE.Dirichlet.matrixReindex_posDef e.symm hy
  have hBeq : ∀ᶠ y in 𝓝 y₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator B v y = g y := by
    filter_upwards [ht.eventually hPDE] with y hy
    exact (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator_reindex e.symm A u hu y).trans hy
  have hc := linear_C3At_of_local_holder hm hα hα1 B v g y₀
    hB.contDiffAt hv.contDiffAt hg.contDiffAt hDB hHv hDg hBP hBeq
  have hvP : v ∘ P = u := by
    funext x
    exact congrArg u (OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x)
  have hh := hc.comp x₀ P.contDiff.contDiffAt
  rwa [hvP] at hh

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1834

noncomputable section WrapFile0579
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCellPeriod {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : EuclideanSpace ℝ ι :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (Pi.single i (b i - a i)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_face_translate {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (y : Fin m → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y)) =
      (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)) + latticeCellPeriod c L a b i := by
  rw [insertNth_eq_add_single i (a i) (b i) y, map_add, map_add]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCoordinateField_periodic {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (F : ι → EuclideanSpace ℝ ι → ℝ)
    (hF : ∀ j x, F j (x + latticeCellPeriod c L a b i) = F j x)
    (x : Fin (m + 1) → ℝ) :
    latticeCoordinateField c F (x + L (Pi.single i (b i - a i))) =
      latticeCoordinateField c F x := by
  funext j
  simp only [latticeCoordinateField, map_add]
  exact hF _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def CompatibleLatticePencilData {n s m : ℕ} (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : Prop :=
  ∀ i,
    (∀ x, r (x + latticeCellPeriod c L a b i) = r x ∧
      B (x + latticeCellPeriod c L a b i) = B x ∧
      u (x + latticeCellPeriod c L a b i) = u x ∧
      v (x + latticeCellPeriod c L a b i) = v x) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) = 0 ∧
      fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) = 0 ∧
      v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) = 0 ∧
      fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) = 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pencil_compatible_lattice_faces {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ)
    (hdata : CompatibleLatticePencilData c L a b r B u v) (t : ℝ) :
    CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v) := by
  intro i y hy
  let F := OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v
  rcases hdata i with hp | ho | hv
  · left
    apply parallelepiped_face_match_of_periodic L (latticeCoordinateField c F)
      (fun z => r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm z)) i (a i) (b i)
    · apply latticeCoordinateField_periodic c L a b i F
      intro j x
      apply OAI.Analysis.PDE.Green.cofactor_secondGreenFlux_periodic_add e _ u v (latticeCellPeriod c L a b i)
      · intro x
        rw [(hp x).2.1, (hp x).2.2.1]
      · exact fun x => (hp x).2.2.1
      · exact fun x => (hp x).2.2.2
    · intro x
      simp only [map_add]
      exact (hp _).1
  · exact Or.inr (Or.inl (ho y hy))
  · right
    right
    obtain ⟨hvu, hdvu, hvl, hdvl⟩ := hv y hy
    have hz (z : Fin (m + 1) → ℝ)
        (hzv : v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L z)) = 0)
        (hzdv : fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L z)) = 0) :
        linearPiola L (latticeCoordinateField c F) z = 0 := by
      have hf : latticeCoordinateField c F (L z) = 0 := by
        funext j
        exact OAI.Analysis.PDE.Green.secondGreenFlux_zero_of_test_jet _ _ _ _ _ hzv hzdv _
      simp only [linearPiola, Function.comp_apply, hf, map_zero]
    exact ⟨congrFun (hz _ hvu hdvu) i, congrFun (hz _ hvl hdvl) i⟩

end OAI.Analysis.PDE.Concentration
end
end WrapFile0579

noncomputable section WrapFile0580
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pulledLatticeFlux {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (p : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  linearPiola L (latticeCoordinateField c F) (OAI.Analysis.PDE.Green.euclideanCoordinates c x) (c p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compatibleLatticeFaces_iff_pullback {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) :
    CompatibleLatticeFaces c L a b r F ↔
      OAI.Analysis.PDE.Green.CompatibleCellFaces c a b
        (fun x => r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))
        (pulledLatticeFlux c L F) := by
  simp only [CompatibleLatticeFaces, OAI.Analysis.PDE.Green.CompatibleCellFaces, pulledLatticeFlux,
    ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pulledLatticeFlux_periodic {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι)
    (hF : ∀ p x, F p (x + (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c w))) = F p x)
    (p : ι) (x : EuclideanSpace ℝ ι) :
    pulledLatticeFlux c L F p (x + w) = pulledLatticeFlux c L F p x := by
  have hp (y : Fin (m + 1) → ℝ) :
      latticeCoordinateField c F (y + L (OAI.Analysis.PDE.Green.euclideanCoordinates c w)) = latticeCoordinateField c F y := by
    funext j
    simp only [latticeCoordinateField, map_add]
    exact hF _ _
  simp only [pulledLatticeFlux, map_add]
  exact congrFun (linearPiola_add_period L (latticeCoordinateField c F) _ hp _) (c p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pulledLatticeFlux_zero {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hF : ∀ p, F p ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))) = 0)
    (p : ι) : pulledLatticeFlux c L F p x = 0 := by
  have hz : latticeCoordinateField c F (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x)) = 0 := funext (fun j => hF _)
  simp only [pulledLatticeFlux, linearPiola, Function.comp_apply, hz, map_zero, Pi.zero_apply]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0580

noncomputable section WrapFile1412
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directional_isometry_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : Differentiable ℝ u) (v : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v = (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) ∘ e := by
  funext x
  exact OAI.Analysis.PDE.Dirichlet.fderiv_isometry_comp e u hu x v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_directional_equation_isometry [FiniteDimensional ℝ E] {n : ℕ}
    (e : E ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (x v : E) (hf : DifferentiableAt ℝ f (e x))
    (heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (e x)] f) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace
      (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e y))))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f (e v) (e x) := by
  rw [directional_isometry_comp e u (hu.differentiable (by norm_num)) v,
    OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v)),
    OAI.Analysis.PDE.Dirichlet.detRealOperator_linearization _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v))]
  exact OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu (e v) hf heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_directional_equation_isometry_on_open [FiniteDimensional ℝ E] {n : ℕ}
    (e : E ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℝ f Ω)
    (heq : ∀ y ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) = f y)
    (x v : E) (hx : e x ∈ Ω) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace
      (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e y))))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f (e v) (e x) := by
  apply moore_directional_equation_isometry e u f hu x v
    ((hf (e x) hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_moore_coefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ N ≥ 0, ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ K, ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)‖ ≤ N) ∧
      (∀ x ∈ K, ∀ y ∈ K,
        ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)-
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)‖ ≤ N*dist x y^α) := by
  obtain ⟨N,hN,hcoef⟩ := OAI.Analysis.PDE.Dirichlet.exists_detRealCoefficient_bound (hΩK := hΩK) hα hR
  refine ⟨N,hN,?_⟩
  intro u U hUn hU₂
  obtain ⟨a,ha,han⟩ := hcoef U hUn
  have hactual (x : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := by
    rw [ha]
    congr 1
    change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j => OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
    rw [hU₂]
    rfl
  constructor
  · intro x hx
    rw [← hactual ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le a ⟨x,hx⟩).trans han
  · intro x hx y hy
    rw [← hactual ⟨x,hx⟩, ← hactual ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le a ⟨x,hx⟩ ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_right han (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1412
