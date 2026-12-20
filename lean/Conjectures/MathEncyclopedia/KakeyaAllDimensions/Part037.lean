import Mathlib.Geometry.Manifold.PartitionOfUnity
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part028

noncomputable section WrapFile1067
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_lower_norm (T D : E →L[ℝ] E) {C : ℝ}
    (hDT : D.comp T = ContinuousLinearMap.id ℝ E) (hD : ‖D‖ ≤ C) (v : E) :
    ‖v‖ ≤ C * ‖T v‖ := by
  have h := D.le_opNorm (T v)
  have he : D (T v) = v := congrArg (fun L : E →L[ℝ] E => L v) hDT
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_bounds_of_inverse (T D A : E →L[ℝ] E)
    {C lam L : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hTD : T.comp D = ContinuousLinearMap.id ℝ E) (hT : ‖T‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hlo : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    ∀ v, (lam / C ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ v (pullbackEllipticOperator T A v) ∧
      inner ℝ v (pullbackEllipticOperator T A v) ≤ (L * C ^ 2) * ‖v‖ ^ 2 := by
  intro v
  rw [pullbackEllipticOperator_form]
  have hda : D.adjoint.comp T.adjoint = ContinuousLinearMap.id ℝ E := by
    have h := congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → (E →L[ℝ] E)) hTD
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h
  have hd : ‖v‖ ≤ C * ‖T.adjoint v‖ := inverse_lower_norm T.adjoint D.adjoint hda
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hD) v
  have ht : ‖T.adjoint v‖ ≤ C * ‖v‖ :=
    (T.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT) (norm_nonneg v))
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖T.adjoint v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg v) hd]
  have hsq' : ‖T.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg (T.adjoint v)) ht]
  constructor
  · apply le_trans _ (hlo (T.adjoint v))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq hlam
    nlinarith
  · exact (hhi (T.adjoint v)).trans (by nlinarith [mul_le_mul_of_nonneg_left hsq' hL])

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1067

noncomputable section WrapFile1069
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this; linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by simp)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_normalized_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 1,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  exact ⟨v, c, G, P, hv, hc, hG, hP, hG0, fun z hz =>
    hchart z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1069

noncomputable section WrapFile0385
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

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
def physicalToNullCurrentPoint (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : OAI.Analysis.Calculus.Current.CurrentSpace d :=
  nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalPacketCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  rotatedCurrent (nullRotation d) (nullIndexedCurrent
    (fun q => OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v q.1 q.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalPacketCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (physicalPacketCurrent h a κ cR cI v) x := by
  apply contDiffAt_rotatedCurrent
  apply contDiffAt_nullIndexedCurrent
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_contDiffAt h a hh κ cR cI v _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_strongDivergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (physicalPacketCurrent h a κ cR cI v) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have hA : ContDiffAt ℝ ∞ (fun q : OAI.Analysis.Calculus.Current.CurrentSpace d =>
      (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v q.1 q.2 : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
      (physicalToNullCurrentPoint d x) :=
    OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_contDiffAt h a hh κ cR cI v _ hx
  apply rotatedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (nullRotation_orthogonal d)
    ((contDiffAt_nullIndexedCurrent hA).differentiableAt (by simp))
  intro j
  apply nullIndexedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (hA.differentiableAt (by simp))
  intro k
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_divergence_zero h a hh κ cR cI v _ hx k

end OAI.Analysis.PDE.Concentration
end
end WrapFile0385

noncomputable section WrapFile0386
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nullImaginaryProjection (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (OAI.Analysis.Calculus.Current.Index d → ℂ) :=
  (ContinuousLinearMap.snd ℝ (OAI.Analysis.Calculus.Current.Index d → ℝ) (OAI.Analysis.Calculus.Current.Index d → ℂ)).comp (nullCoordinateProjection d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullImaginaryProjection_apply (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    nullImaginaryProjection d x = (nullCoordinateProjection d x).2 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullImaginaryProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryDirection (nullIndexEquiv d i) α := by
  rw [nullImaginaryProjection_apply, nullCoordinateProjection_coordinateVector]
  fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  ext j
  by_cases hj : j = nullIndexEquiv d i <;> simp [hj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : nullImaginaryProjection d x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x)) := by
  apply Matrix.ext
  intro a b
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x a b =
    OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x) (nullIndexEquiv d a) (nullIndexEquiv d b)
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.Calculus.Quaternion.imaginaryHessian]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  rw [second_fderiv_comp_linear_on (nullImaginaryProjection d) hU hf hx,
    nullImaginaryProjection_coordinateVector, nullImaginaryProjection_coordinateVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      matrixConjugationCLM (nullRotation d)
        (nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (physicalToNullCurrentPoint d x).2)) := by
  have hpre : IsOpen ((nullImaginaryProjection d) ⁻¹' U) :=
    hU.preimage (nullImaginaryProjection d).continuous
  have hfc := hf.comp_continuousLinearMap (nullImaginaryProjection d)
  have hcov := quaternionHessian_slot_comp_on OAI.Analysis.Calculus.Quaternion.threeSlots hpre hfc (nullRotation d) x hx
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  rw [hcov]
  change matrixConjugationCLM (nullRotation d)
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) = _
  congr 1
  exact quaternionHessian_nullImaginary hU hf _ hx

end OAI.Analysis.PDE.Concentration
end
end WrapFile0386

noncomputable section WrapFile0387
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalMatrix {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_eq {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix M = matrixConjugationCLM (nullRotation d) (nullMatrixReindex d M) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_mul {d : ℕ} (M N : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix M * physicalMatrix N = physicalMatrix (M * N) := by
  have hR := realLift_orthogonal (nullRotation_orthogonal d)
  unfold physicalMatrix
  calc
    _ = (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
        (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) * (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ) *
        N.submatrix (nullIndexEquiv d) (nullIndexEquiv d) * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) := by
      simp only [Matrix.mul_assoc]
    _ = (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *
        (M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
          N.submatrix (nullIndexEquiv d) (nullIndexEquiv d)) * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) := by
      rw [hR, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.submatrix_mul_equiv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem physicalMatrix_zero (d : ℕ) :
    physicalMatrix (0 : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) = 0 := by
  simp [physicalMatrix]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalMatrix_mul_zero {d : ℕ} {M N : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)}
    (hMN : M * N = 0) : physicalMatrix M * physicalMatrix N = 0 := by
  rw [physicalMatrix_mul, hMN, physicalMatrix_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_eq_physicalMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalPacketCurrent h a κ cR cI v x =
      physicalMatrix (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) := rfl

end OAI.Analysis.PDE.Concentration
end
end WrapFile0387

noncomputable section WrapFile0484
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullMatrixReindex_isHermitian {d : ℕ}
    {M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} (hM : Matrix.IsHermitian M) :
    Matrix.IsHermitian (nullMatrixReindex d M) :=
  hM.submatrix (nullIndexEquiv d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullMatrixReindex_posSemidef {d : ℕ}
    {M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} (hM : (OAI.OLinearAlgebra.Moore.complexify M).PosSemidef) :
    (OAI.OLinearAlgebra.Moore.complexify (nullMatrixReindex d M)).PosSemidef :=
  hM.submatrix (fun p : Fin (d + 2) × Fin 2 => (nullIndexEquiv d p.1, p.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixConjugationCLM_isHermitian {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hM : Matrix.IsHermitian M) :
    Matrix.IsHermitian (matrixConjugationCLM R M) :=
  Matrix.isHermitian_conjTranspose_mul_mul (OAI.Analysis.PDE.Dirichlet.realLift R) hM

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixConjugationCLM_posSemidef {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hM : (OAI.OLinearAlgebra.Moore.complexify M).PosSemidef) :
    (OAI.OLinearAlgebra.Moore.complexify (matrixConjugationCLM R M)).PosSemidef := by
  change (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R)).PosSemidef
  rw [OAI.OLinearAlgebra.Moore.complexify_mul, OAI.OLinearAlgebra.Moore.complexify_mul, OAI.OLinearAlgebra.Moore.complexify_star]
  exact hM.conjTranspose_mul_mul_same _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    Matrix.IsHermitian (physicalPacketCurrent h a κ cR cI v x) := by
  apply matrixConjugationCLM_isHermitian
  apply nullMatrixReindex_isHermitian
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_isHermitian h a hh κ cR cI v _ _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_posSemidef {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (physicalPacketCurrent h a κ cR cI v x)).PosSemidef := by
  apply matrixConjugationCLM_posSemidef
  apply nullMatrixReindex_posSemidef
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_posSemidef h a hh κ cR cI v _ _ hx

end OAI.Analysis.PDE.Concentration
end
end WrapFile0484

noncomputable section WrapFile0486
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem fin_cases_one_f486 {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nullRotation_time_entry {d : ℕ} (M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    (matrixConjugationCLM (nullRotation d) (nullMatrixReindex d M) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent M := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let N : Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) := nullMatrixReindex d M
  change (((OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * N * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)) 0 0).re = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [
    nullRotation, Fin.sum_univ_succ, OAI.Analysis.PDE.Dirichlet.realLift_apply,
    N, nullMatrixReindex_apply, OAI.Analysis.Calculus.Current.timeComponent]
  simp only [← mul_assoc, ← pow_two, hs]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_time_entry {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalPacketCurrent h a κ cR cI v x 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) :=
  nullRotation_time_entry _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPacketCurrent_time_pos {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 ≤ 0) :
    0 < (physicalPacketCurrent h a κ cR cI v x 0 0).re := by
  rw [physicalPacketCurrent_time_entry]
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_time_pos h a hh ha κ cR cI v _ _ hx hr

end OAI.Analysis.PDE.Concentration
end
end WrapFile0486

noncomputable section WrapFile1360
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceRight_add_left (D R A : E →L[ℝ] E) :
    traceRight (D + R) A = traceRight D A + traceRight R A := by
  simp [traceRight, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceRight_smul_left (t : ℝ) (D A : E →L[ℝ] E) :
    traceRight (t • D) A = t * traceRight D A := by
  simp [traceRight, ContinuousLinearMap.toLinearMap_smul]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceRight_neg_left (D A : E →L[ℝ] E) : traceRight (-D) A = -traceRight D A := by
  simp [traceRight, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceRight_rankOne_left (A : E →L[ℝ] E) (v : E) :
    traceRight (rankOne ℝ v v) A = inner ℝ v (A v) := by
  rw [← traceRight_rankOne A v v]
  exact LinearMap.trace_mul_comm ℝ A.toLinearMap (rankOne ℝ v v).toLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_traceRight_bound (D A : E →L[ℝ] E) :
    |traceRight D A| ≤ Module.finrank ℝ E * ‖A‖ * ‖D‖ := by
  have hm := mul_le_mul_of_nonneg_left (A.opNorm_comp_le D) (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm (A.comp D)).trans
    (by simpa only [mul_assoc] using hm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_entry_recovery (A B R : E →L[ℝ] E) (v : E) {t delta lam N : ℝ}
    (_ : 0 ≤ lam) (_ : 0 ≤ N)
    (hA : lam ≤ inner ℝ v (A v)) (hB : lam ≤ inner ℝ v (B v))
    (hAn : ‖A‖ ≤ N) (hBn : ‖B‖ ≤ N)
    (hupper : delta ≤ traceRight (t • rankOne ℝ v v + R) A)
    (hlower : -delta ≤ traceRight (-(t • rankOne ℝ v v + R)) B) :
    lam * |t| ≤ |delta| + Module.finrank ℝ E * N * ‖R‖ := by
  have hRA : |traceRight R A| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R A).trans (by gcongr)
  have hRB : |traceRight R B| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R B).trans (by gcongr)
  rw [traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hupper
  rw [traceRight_neg_left, traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hlower
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hmul := mul_le_mul_of_nonneg_left hB ht
    linarith [le_abs_self delta, neg_abs_le (traceRight R B)]
  · rw [abs_of_nonpos ht]
    have hmul := mul_le_mul_of_nonpos_left hA ht
    linarith [neg_abs_le delta, le_abs_self (traceRight R A)]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1360

noncomputable section WrapFile1376
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_remainder_operator_norm (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, inner ℝ ν v = 0 → inner ℝ ν w = 0 →
      |inner ℝ (H v) w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, inner ℝ ν v = 0 → |inner ℝ (H ν) v| ≤ M * ‖v‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 4 * T + 4 * M := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (toDual ℝ E).toContinuousLinearMap.comp H
  let R := H - inner ℝ (H ν) ν • rankOne ℝ ν ν
  have hB (v w : E) : B v w = inner ℝ (H v) w := rfl
  have hs (v w : E) : B v w = B w v := by
    rw [hB, hB]
    exact (hH v w).trans (real_inner_comm v (H w)).symm
  have he (v w : E) : inner ℝ (R v) w =
      B v w - B ν ν * inner ℝ ν v * inner ℝ ν w := by
    simp only [R, sub_apply, smul_apply, rankOne_apply, inner_sub_left,
      real_inner_smul_left, hB]
    ring
  have hunit (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |inner ℝ (R v) w| ≤ 4 * T + 4 * M := by
    rw [he]
    exact OAI.Analysis.PDE.Dirichlet.normal_remainder_abs_bound B hν hv hw hs hT hM ht hm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  change ‖R v‖ ≤ 4 * T + 4 * M
  by_cases hz : R v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖R v‖ := norm_pos_iff.mpr hz
  let w := (‖R v‖⁻¹ : ℝ) • R v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (R v) w = ‖R v‖ := by
    rw [show w = (‖R v‖⁻¹ : ℝ) • R v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hb := hunit v w hv.le hw.le
  rwa [hi, abs_of_nonneg (norm_nonneg _)] at hb

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1376

noncomputable section WrapFile1016
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_coordinateVector {n s : ℕ} (ν : CoordinateSpace n s) (i : Fin n × Fin s) :
    ⟪ν, coordinateVector i⟫_ℝ = ν i := by
  simp [coordinateVector, EuclideanSpace.inner_single_right]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realNormalRemainder {n s : ℕ} (ψ : CoordinateSpace n s → ℝ)
    (x ν : CoordinateSpace n s) : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun i j ↦ realHessian ψ x i j - fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realNormalRemainder_isSymm {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (ν : CoordinateSpace n s) :
    (realNormalRemainder ψ x ν).IsSymm := by
  have hH := realHessian_isSymm hψ
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hH i) j
  change realHessian ψ x j i = realHessian ψ x i j at hij
  change realHessian ψ x j i - _ * ν j * ν i = realHessian ψ x i j - _ * ν i * ν j
  rw [hij]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_normal_split {n s : ℕ} (e : Fin s → Q)
    (ψ : CoordinateSpace n s → ℝ) (x ν : CoordinateSpace n s) :
    quaternionHessian e ψ x = OAI.Analysis.Calculus.Quaternion.hessianMap e (realNormalRemainder ψ x ν) +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e ν) := by
  have heq : realHessian ψ x = realNormalRemainder ψ x ν +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • (Matrix.of (fun i j ↦ ν i * ν j)) := by
    apply Matrix.ext
    intro i j
    simp only [realNormalRemainder, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  rw [quaternionHessian, heq, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
  change OAI.Analysis.Calculus.Quaternion.hessianMap e (realNormalRemainder ψ x ν) +
    fderiv ℝ (fderiv ℝ ψ) x ν ν • OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ ν i * ν j) = _
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realNormalRemainder_norm_le {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x ν : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) :
    ‖realNormalRemainder ψ x ν‖ ≤ 4 * T + 4 * M := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have h := normal_remainder_abs_bound (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (norm_coordinateVector i)) (le_of_eq (norm_coordinateVector j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simpa only [realNormalRemainder, realHessian, Real.norm_eq_abs, inner_coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_outer_tangent {n : ℕ} (ν z : Fin n → Q)
    (h : quaternionPairing ν z = 0) : quaternionForm (OAI.Analysis.Calculus.Quaternion.outer ν) z = 0 := by
  change quaternionForm (Matrix.of (fun i j ↦ ν i * star (ν j))) z = 0
  rw [quaternionForm_tensor]
  change (∑ i, star (z i) * ν i) * quaternionPairing ν z = 0
  rw [h, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pure_normal_hessian_bound (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CoordinateSpace (n + 1) 4 → ℝ)
      (x ν : CoordinateSpace (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν) z = 0 →
        c * (quaternionForm 1 z).re ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) z).re) →
      |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)| ≤ F →
      |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C := by
  let K := hessianMapBound (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots * (4 * T + 4 * M)
  let L := ‖gradientCoordinateCLM (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots‖
  obtain ⟨C, hC, hbound⟩ := normal_parameter_bound_of_bounded_data n K L c F hc
  refine ⟨C, hC, ?_⟩
  intro ψ x ν hψ hν ht hm htq hdet
  let A := OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (realNormalRemainder ψ x ν)
  let g := OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν
  have hA : ‖A‖ ≤ K := (hessianMap_norm_le OAI.Analysis.Calculus.Quaternion.fourSlots _).trans
    (mul_le_mul_of_nonneg_left (realNormalRemainder_norm_le hψ hν hT hM ht hm)
      (hessianMapBound_nonneg OAI.Analysis.Calculus.Quaternion.fourSlots))
  have hg : ‖g‖ ≤ L := by simpa only [g, L, hν, mul_one] using gradientMap_norm_le OAI.Analysis.Calculus.Quaternion.fourSlots ν
  have hAH : A.IsHermitian := OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots _ (realNormalRemainder_isSymm hψ ν)
  have hunit : quaternionPairing g g = 1 := by
    simpa only [g, hν, one_pow, one_smul] using quaternionPairing_gradient_self ν
  have hsplit := quaternionHessian_normal_split OAI.Analysis.Calculus.Quaternion.fourSlots ψ x ν
  have hcoercive : ∀ z, quaternionPairing g z = 0 →
      c * (quaternionForm 1 z).re ≤ (quaternionForm A z).re := by
    intro z hz
    have h := htq z hz
    rw [hsplit, quaternionForm_add, quaternionForm_smul_matrix,
      quaternionForm_outer_tangent _ _ hz, smul_zero, add_zero] at h
    exact h
  apply hbound A g _ hA hg hAH hunit hcoercive
  simpa only [A, g, ← hsplit] using hdet

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1016

noncomputable section WrapFile1017
open Filter
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    quaternionForm (A - B) z = quaternionForm A z - quaternionForm B z := by
  simp only [quaternionForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_lower_of_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (_ : A.IsHermitian) (r : ℝ)
    (hshift : (OAI.OLinearAlgebra.Moore.complexify (A - r • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) : r * (quaternionForm 1 z).re ≤ (quaternionForm A z).re := by
  have hH : (A - r • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hshift.isHermitian
  have h := (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff hH).mp hshift z
  rw [quaternionForm_sub, quaternionForm_smul_matrix] at h
  change 0 ≤ (quaternionForm A z).re - r * (quaternionForm 1 z).re at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGradient_of_normal {n s : ℕ} (e : Fin s → Q)
    {r : CoordinateSpace n s → ℝ} {x ν : CoordinateSpace n s} {k : ℝ}
    (h : fderiv ℝ r x = k • innerSL ℝ ν) :
    quaternionGradient e r x = k • OAI.Analysis.Calculus.Quaternion.gradientMap e ν := by
  funext a
  simp only [quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, realGradient, h, smul_apply,
    innerSL_apply_apply, inner_coordinateVector, Pi.smul_apply, Finset.smul_sum,
    smul_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionPairing_smul_left {n : ℕ} (a : ℝ) (u v : Fin n → Q) :
    quaternionPairing (a • u) v = a • quaternionPairing u v := by
  simp [quaternionPairing, Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_quaternionHessian_coercive {n : ℕ}
    {B₀ r u : CoordinateSpace n 4 → ℝ} {x ν : CoordinateSpace n 4}
    {a b r₀ k : ℝ} (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hnormal : fderiv ℝ r x = k • innerSL ℝ ν)
    (hb : 0 ≤ b) (hba : b ≤ a) (hr₀ : 0 ≤ r₀)
    (hbase : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
      (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) (hz : quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν) z = 0) :
    (b * r₀) * (quaternionForm 1 z).re ≤
      (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) z).re := by
  have hz' : quaternionPairing (quaternionGradient OAI.Analysis.Calculus.Quaternion.fourSlots r x) z = 0 := by
    rw [quaternionGradient_of_normal OAI.Analysis.Calculus.Quaternion.fourSlots hnormal, quaternionPairing_smul_left, hz, smul_zero]
  have htan := boundary_quaternionHessian_tangent OAI.Analysis.Calculus.Quaternion.fourSlots hr hu hrne hzero hfactor z hz'
  have hR := quaternionForm_lower_of_shift (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hr.contDiffAt) r₀ hconvex z
  have hB := (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀.contDiffAt)).mp hbase z
  have hI : 0 ≤ (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) z).re := by
    apply (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff Matrix.isHermitian_one).mp
    · rw [OAI.OLinearAlgebra.Moore.complexify_one]
      exact Matrix.PosSemidef.one
  have heq : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x + quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    simpa only [one_smul] using quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hu 1 x
  rw [heq, quaternionForm_add, htan]
  change b * r₀ * (quaternionForm 1 z).re ≤
    (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) z).re +
      a * (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) z).re
  have ha : 0 ≤ a := hb.trans hba
  have h1 := mul_le_mul_of_nonneg_left hR ha
  have h2 := mul_le_mul_of_nonneg_right hba (mul_nonneg hr₀ hI)
  nlinarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1017

noncomputable section WrapFile1018
open Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_add {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) = fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [heq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_abs_le (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    |H v w| ≤ ‖H‖ * ‖v‖ * ‖w‖ := by
  calc
    |H v w| = ‖H v w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖H v‖ * ‖w‖ := (H v).le_opNorm w
    _ ≤ (‖H‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_tangent_hessian_bound [CompleteSpace E]
    {B₀ r u : E → ℝ} {x v w : E} {a A : ℝ}
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (ha : 0 ≤ a) (haA : a ≤ A) (hv : fderiv ℝ r x v = 0) (hw : fderiv ℝ r x w = 0) :
    |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v w| ≤
      (‖fderiv ℝ (fderiv ℝ B₀) x‖ + A * ‖fderiv ℝ (fderiv ℝ r) x‖) * ‖v‖ * ‖w‖ := by
  rw [second_fderiv_add hB₀ hu]
  simp only [add_apply]
  rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
  calc
    |fderiv ℝ (fderiv ℝ B₀) x v w + a * fderiv ℝ (fderiv ℝ r) x v w| ≤
        |fderiv ℝ (fderiv ℝ B₀) x v w| + |a * fderiv ℝ (fderiv ℝ r) x v w| := abs_add_le _ _
    _ = |fderiv ℝ (fderiv ℝ B₀) x v w| + a * |fderiv ℝ (fderiv ℝ r) x v w| := by
      rw [abs_mul, abs_of_nonneg ha]
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        a * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) := add_le_add (bilinear_abs_le _ v w) (mul_le_mul_of_nonneg_left (bilinear_abs_le _ v w) ha)
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        A * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_right haA (by positivity))
    _ = _ := by ring

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1018

noncomputable section WrapFile1036
open scoped InnerProductSpace Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_norm_of_normal_components {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x ν : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖)
    (hn : |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤
      (Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * (4 * T + 4 * M + C) := by
  apply hessian_norm_le_of_entry_bound ψ x (by positivity)
  intro i j
  have hv : |ν i| ≤ 1 := by
    simpa only [inner_coordinateVector, hν, norm_coordinateVector, mul_one] using
      abs_real_inner_le_norm ν (coordinateVector i)
  have hw : |ν j| ≤ 1 := by
    simpa only [inner_coordinateVector, hν, norm_coordinateVector, mul_one] using
      abs_real_inner_le_norm ν (coordinateVector j)
  have hrem := normal_remainder_abs_bound (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (norm_coordinateVector i)) (le_of_eq (norm_coordinateVector j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simp only [inner_coordinateVector] at hrem
  have hprod : |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| ≤ C := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul hn hv (abs_nonneg _) hC) hw
        (abs_nonneg _) (mul_nonneg hC zero_le_one)
      _ = C := by ring
  calc
    |realHessian ψ x i j| = |(fderiv ℝ (fderiv ℝ ψ) x (coordinateVector i) (coordinateVector j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j) +
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := by rw [sub_add_cancel]; rfl
    _ ≤ |fderiv ℝ (fderiv ℝ ψ) x (coordinateVector i) (coordinateVector j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| +
        |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := abs_add_le _ _
    _ ≤ 4 * T + 4 * M + C := add_le_add hrem hprod

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem full_hessian_bound_of_tangential_data (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CoordinateSpace (n + 1) 4 → ℝ)
      (x ν : CoordinateSpace (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν) z = 0 →
        c * (quaternionForm 1 z).re ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) z).re) →
      |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)| ≤ F →
      ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ C := by
  obtain ⟨N, hN, hn⟩ := pure_normal_hessian_bound n T M c F hT hM hc
  let C := (Fintype.card (Fin (n + 1) × Fin 4) : ℝ) ^ 2 * (4 * T + 4 * M + N)
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  intro ψ x ν hψ hν ht hm hq hdet
  exact (hessian_norm_of_normal_components hψ hν hT hM hN.le ht hm
    (hn ψ x ν hψ hν ht hm hq hdet)).trans (by dsimp [C]; linarith)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1036

noncomputable section WrapFile0356
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev TransverseSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianFrequencyK {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (η none + ‖η‖) / Real.sqrt 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transverseFrequency {d : ℕ} : OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj (some i)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  (gaussianFrequencyK η)⁻¹ • transverseFrequency η

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianPhaseMap {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  Real.sqrt (gaussianFrequencyK p.2 / (2 * Real.pi)) • (p.1 - gaussianVelocity p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_gaussianFrequencyK {d : ℕ} :
    Continuous (gaussianFrequencyK : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) := by
  exact ((EuclideanSpace.proj none).continuous.add continuous_norm).div_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianFrequencyK_ne_zero_frequency {d : ℕ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : 0 < gaussianFrequencyK η) : η ≠ 0 := by
  intro h
  subst η
  simp [gaussianFrequencyK] at hη

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_gaussianFrequencyK {d : ℕ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hη : η ≠ 0) :
    ContDiffAt ℝ ∞ gaussianFrequencyK η :=
  ((EuclideanSpace.proj none).contDiff.contDiffAt.add (contDiffAt_norm ℝ hη)).div_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_gaussianVelocity {d : ℕ} :
    ContDiffOn ℝ ∞ (gaussianVelocity (d := d)) {η | 0 < gaussianFrequencyK η} := by
  intro η hη
  exact (((contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hη)).inv hη.ne').smul
    transverseFrequency.contDiff.contDiffAt).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_gaussianPhaseMap {d : ℕ} :
    ContDiffOn ℝ ∞ (gaussianPhaseMap (d := d))
      {p | 0 < gaussianFrequencyK p.2} := by
  intro p hp
  have hk : ContDiffAt ℝ ∞ (fun q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      gaussianFrequencyK q.2) p :=
    (contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hp)).comp p contDiffAt_snd
  have hv : ContDiffAt ℝ ∞ (fun q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      gaussianVelocity q.2) p :=
    (hk.inv hp.ne').smul (transverseFrequency.contDiff.contDiffAt.comp p contDiffAt_snd)
  exact (((hk.div_const _).sqrt (ne_of_gt (div_pos hp (by positivity)))).smul
    (contDiffAt_fst.sub hv)).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianPhaseMap_norm_sq {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    {L : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ gaussianFrequencyK η) :
    Real.pi * ‖Real.sqrt L • gaussianPhaseMap (W, η)‖ ^ 2 =
      L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 := by
  have hs : 0 ≤ gaussianFrequencyK η / (2 * Real.pi) := div_nonneg hη (by positivity)
  simp only [gaussianPhaseMap, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hs]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianPhaseMap_exponential {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    {L : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ gaussianFrequencyK η) :
    standardGaussian (Real.sqrt L • gaussianPhaseMap (W, η)) =
      Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  unfold standardGaussian
  congr 1
  rw [neg_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, gaussianPhaseMap_norm_sq W η hL hη]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianPhaseMap_inverse_exponential {d : ℕ} (W : TransverseSpace d)
    (η : OAI.Analysis.Calculus.Current.SpatialSpace d) {L : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ gaussianFrequencyK η) :
    inverseStandardGaussian (Real.sqrt L • gaussianPhaseMap (W, η)) =
      Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  unfold inverseStandardGaussian
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, gaussianPhaseMap_norm_sq W η hL hη]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_sourceGaussian {d : ℕ} (W : TransverseSpace d) {L : ℝ} (hL : 0 ≤ L) :
    ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
      (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ)))
      {ξ | 0 < gaussianFrequencyK ξ} := by
  have hp : ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => gaussianPhaseMap (W, ξ))
      {ξ | 0 < gaussianFrequencyK ξ} :=
    contDiffOn_gaussianPhaseMap.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply (contDiff_standardGaussian.comp_contDiffOn (hp.const_smul (Real.sqrt L))).congr
  intro ξ hξ
  exact (gaussianPhaseMap_exponential W ξ hL hξ.le).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_sourceInverseGaussian {d : ℕ} (W : TransverseSpace d) {L : ℝ} (hL : 0 ≤ L) :
    ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
      ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ)))
      {ξ | 0 < gaussianFrequencyK ξ} := by
  have hp : ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => gaussianPhaseMap (W, ξ))
      {ξ | 0 < gaussianFrequencyK ξ} :=
    contDiffOn_gaussianPhaseMap.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply (contDiff_inverseStandardGaussian.comp_contDiffOn (hp.const_smul (Real.sqrt L))).congr
  intro ξ hξ
  exact (gaussianPhaseMap_inverse_exponential W ξ hL hξ.le).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_gaussian_phase_jets {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) (hSpos : ∀ η ∈ S, 0 < gaussianFrequencyK η)
    (w₀ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ η ∈ S, ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun ξ => Complex.exp
        (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
        C * L ^ ((n : ℝ) / 2) := by
  have hU : IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_gaussianFrequencyK.comp continuous_snd)
  obtain ⟨C, hC, hc⟩ := uniform_local_gaussian_jets
    (isCompact_closedBall (0 : TransverseSpace d) w₀) hS hU
    (fun p hp => hSpos p.2 hp.2) contDiffOn_gaussianPhaseMap N
  refine ⟨C, hC, ?_⟩
  intro W hW η hη L hL n hn
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hb := hc W (by simpa using hW) η hη (Real.sqrt L) hs n hn
  rw [sqrt_pow_eq_half_rpow (by linarith)] at hb
  have hneigh : ∀ᶠ ξ in 𝓝 η, 0 < gaussianFrequencyK ξ :=
    (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK).mem_nhds (hSpos η hη)
  have he : (fun ξ => standardGaussian (Real.sqrt L • gaussianPhaseMap (W, ξ))) =ᶠ[𝓝 η]
      (fun ξ => Complex.exp (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) := by
    filter_upwards [hneigh] with ξ hξ
    exact gaussianPhaseMap_exponential W ξ (by linarith) hξ.le
  rwa [(he.iteratedFDeriv ℝ n).self_of_nhds] at hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_inverse_gaussian_phase_jets {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) (hSpos : ∀ η ∈ S, 0 < gaussianFrequencyK η)
    (w₀ R : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ η ∈ S, ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W - gaussianVelocity η‖ ≤ R →
      ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun ξ => Complex.exp
        ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
        C * L ^ ((n : ℝ) / 2) := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn continuous_gaussianFrequencyK.continuousOn
  have hU : IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_gaussianFrequencyK.comp continuous_snd)
  obtain ⟨C, hC, hc⟩ := uniform_local_inverse_gaussian_jets
    (isCompact_closedBall (0 : TransverseSpace d) w₀) hS hU
    (fun p hp => hSpos p.2 hp.2) contDiffOn_gaussianPhaseMap N
    (Real.sqrt (A / (2 * Real.pi)) * R)
  refine ⟨C, hC, ?_⟩
  intro W hW η hη L hL hR n hn
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hkA : gaussianFrequencyK η ≤ A := (le_abs_self _).trans (hA η hη)
  have hbR : ‖Real.sqrt L • gaussianPhaseMap (W, η)‖ ≤ Real.sqrt (A / (2 * Real.pi)) * R := by
    simp only [gaussianPhaseMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ = Real.sqrt (gaussianFrequencyK η / (2 * Real.pi)) *
          (Real.sqrt L * ‖W - gaussianVelocity η‖) := by ring
      _ ≤ Real.sqrt (A / (2 * Real.pi)) * (Real.sqrt L * ‖W - gaussianVelocity η‖) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right hkA (by positivity))) (by positivity)
      _ ≤ Real.sqrt (A / (2 * Real.pi)) * R :=
        mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
  have hb := hc W (by simpa using hW) η hη (Real.sqrt L) hs hbR n hn
  rw [sqrt_pow_eq_half_rpow (by linarith)] at hb
  have hneigh : ∀ᶠ ξ in 𝓝 η, 0 < gaussianFrequencyK ξ :=
    (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK).mem_nhds (hSpos η hη)
  have he : (fun ξ => inverseStandardGaussian (Real.sqrt L • gaussianPhaseMap (W, ξ))) =ᶠ[𝓝 η]
      (fun ξ => Complex.exp ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) := by
    filter_upwards [hneigh] with ξ hξ
    exact gaussianPhaseMap_inverse_exponential W ξ (by linarith) hξ.le
  rwa [(he.iteratedFDeriv ℝ n).self_of_nhds] at hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0356

noncomputable section WrapFile0359
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radialAngularCutoff {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (scale : ℝ) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ρ η * χ (scale • gaussianVelocity η)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialAngularCutoff_zero_near {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (χ : TransverseSpace d → ℂ) (scale : ℝ) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : η ∉ tsupport ρ) : radialAngularCutoff ρ χ scale =ᶠ[𝓝 η] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hη] with ξ hξ
  simp [radialAngularCutoff, hξ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_radialAngularCutoff {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (scale : ℝ) :
    ContDiff ℝ ∞ (radialAngularCutoff ρ χ scale) := by
  apply contDiff_iff_contDiffAt.mpr
  intro η
  by_cases hη : η ∈ tsupport ρ
  · have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
      isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
    have hv := (contDiffOn_gaussianVelocity η (hpos η hη)).contDiffAt (hU.mem_nhds (hpos η hη))
    exact hρ.contDiffAt.mul (hχ.contDiffAt.comp η (hv.const_smul scale))
  · exact contDiffAt_const.congr_of_eventuallyEq (radialAngularCutoff_zero_near χ scale hη)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialAngularCutoff_jets {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (radialAngularCutoff ρ χ scale) η‖ ≤ C * scale ^ n := by
  have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  obtain ⟨A, hA, ha⟩ := hcρ.exists_bound_iteratedFDeriv hρ N
  obtain ⟨B, hB, hb⟩ := local_scaled_compact_symbol_jets hχ hcχ hcρ hU hpos
    contDiffOn_gaussianVelocity N
  refine ⟨2 ^ N * A * B, by positivity, ?_⟩
  intro scale hs n hn η
  by_cases hη : η ∈ tsupport ρ
  · have hv : ContDiffOn ℝ ∞ (fun ξ => χ (scale • gaussianVelocity ξ))
        {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} := by
      exact hχ.comp_contDiffOn (contDiffOn_gaussianVelocity.const_smul scale)
    have hh := local_scaled_product_jets hU hρ.contDiffOn hv hA hB (by linarith)
      (hpos η hη) n
      (fun j hj => (ha j (hj.trans hn) η).trans
        (le_mul_of_one_le_right hA (one_le_pow₀ hs)))
      (fun j hj => hb η hη scale hs j (hj.trans hn))
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hA) hB)
      (pow_nonneg (by linarith) n))
  · have he := (radialAngularCutoff_zero_near χ scale hη).iteratedFDeriv ℝ n
    rw [he.self_of_nhds]
    simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
    positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialAngularCutoff_zero_near_large_velocity {d : ℕ}
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) {χ : TransverseSpace d → ℂ} {R scale : ℝ}
    (hχ : tsupport χ ⊆ closedBall 0 R) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : 0 < gaussianFrequencyK η) (hlarge : R < ‖scale • gaussianVelocity η‖) :
    radialAngularCutoff ρ χ scale =ᶠ[𝓝 η] 0 := by
  have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity η hη).contDiffAt (hU.mem_nhds hη)).continuousAt
  have hh : ∀ᶠ ξ in 𝓝 η, R < ‖scale • gaussianVelocity ξ‖ :=
    (hv.const_smul scale).norm.eventually (Ioi_mem_nhds hlarge)
  filter_upwards [hh] with ξ hξ
  have hz : χ (scale • gaussianVelocity ξ) = 0 := by
    by_contra hn
    have hm := hχ (subset_closure (show scale • gaussianVelocity ξ ∈ Function.support χ from hn))
    have hm' : ‖scale • gaussianVelocity ξ‖ ≤ R := by simpa using hm
    exact (not_le.mpr hξ) hm'
  simp [radialAngularCutoff, hz]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0359

noncomputable section WrapFile0360
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianB0 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (1 + inner ℝ (gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianB1 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (inner ℝ (Complex.I • gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianB {d : ℕ} (j : Fin 2) (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  if j = 0 then gaussianB0 p else gaussianB1 p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianForwardAmplitude {d : ℕ} (j : Fin 2)
    (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  (gaussianB j p * (gaussianFrequencyK p.2) ^ ((d : ℝ) / 2) : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianInverseAmplitude {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ((gaussianB0 p)⁻¹ * (gaussianFrequencyK p.2) ^ (-(d : ℝ) / 2) : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_gaussianB0 {d : ℕ} {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hp : 0 < gaussianFrequencyK p.2) : ContDiffAt ℝ ∞ gaussianB0 p := by
  have hU : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity p.2 hp).contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_snd
  exact (contDiffAt_const.add ((hv.inner ℝ contDiffAt_fst).div_const _)).div_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_gaussianB1 {d : ℕ} {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hp : 0 < gaussianFrequencyK p.2) : ContDiffAt ℝ ∞ gaussianB1 p := by
  have hU : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity p.2 hp).contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_snd
  exact (((hv.const_smul Complex.I).inner ℝ contDiffAt_fst).div_const _).div_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_gaussianB {d : ℕ} (j : Fin 2) {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hp : 0 < gaussianFrequencyK p.2) : ContDiffAt ℝ ∞ (gaussianB j) p := by
  by_cases hj : j = 0
  · have he : gaussianB (d := d) j = gaussianB0 := by ext q; simp [gaussianB, hj]
    rw [he]
    exact contDiffAt_gaussianB0 hp
  · have he : gaussianB (d := d) j = gaussianB1 := by ext q; simp [gaussianB, hj]
    rw [he]
    exact contDiffAt_gaussianB1 hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianB0_pos_of_small {d : ℕ} {W : TransverseSpace d} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hW : ‖W‖ ≤ 1) (hv : ‖gaussianVelocity η‖ ≤ 1) : 0 < gaussianB0 (W, η) := by
  have hi := neg_le_of_abs_le (abs_real_inner_le_norm (gaussianVelocity η) W)
  have hn : ‖gaussianVelocity η‖ * ‖W‖ ≤ 1 :=
    (mul_le_mul hv hW (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  apply div_pos _ (Real.sqrt_pos.2 (by norm_num))
  dsimp at hi ⊢
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_gaussianForwardAmplitude {d : ℕ} (j : Fin 2) :
    ContDiffOn ℝ ∞ (gaussianForwardAmplitude (d := d) j)
      {p | 0 < gaussianFrequencyK p.2} := by
  intro p hp
  have hk := (contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hp)).comp p contDiffAt_snd
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((contDiffAt_gaussianB j hp).mul (hk.rpow_const_of_ne hp.ne'))).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_gaussianInverseAmplitude {d : ℕ} :
    ContDiffOn ℝ ∞ (gaussianInverseAmplitude (d := d))
      {p | 0 < gaussianFrequencyK p.2 ∧ 0 < gaussianB0 p} := by
  intro p hp
  have hk := (contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hp.1)).comp p contDiffAt_snd
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (((contDiffAt_gaussianB0 hp.1).inv hp.2.ne').mul (hk.rpow_const_of_ne hp.1.ne'))).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_local_family_spatial_jets
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {K : Set P} {S : Set E} {U : Set (P × E)}
    (hK : IsCompact K) (hS : IsCompact S) (hU : IsOpen U) (hKU : K ×ˢ S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ S, ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => f (p, y)) x‖ ≤ C := by
  obtain ⟨g, hg, he⟩ := exists_global_smooth_extension_near_compact (hK.prod hS) hU hKU hf
  obtain ⟨C, hC, hc⟩ := compact_family_spatial_jets hg hK hS N
  refine ⟨C, by linarith, ?_⟩
  intro p hp x hx n hn
  have he' : (fun y => g (p, y)) =ᶠ[𝓝 x] (fun y => f (p, y)) :=
    (he (p, x) ⟨hp, hx⟩).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  rw [← (he'.iteratedFDeriv ℝ n).self_of_nhds]
  exact hc p hp x hx n hn

end OAI.Analysis.PDE.Concentration
end
end WrapFile0360

noncomputable section WrapFile0361
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianForwardCore {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianForwardAmplitude j (W, η) * Complex.exp
      (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardCore_zero_near {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : η ∉ tsupport ρ) : gaussianForwardCore j ρ χ L W =ᶠ[𝓝 η] 0 := by
  filter_upwards [radialAngularCutoff_zero_near χ (Real.sqrt L) hη] with ξ hξ
  simp [gaussianForwardCore, hξ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_gaussianForwardCore {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) {L : ℝ} (hL : 0 ≤ L)
    (W : TransverseSpace d) : ContDiff ℝ ∞ (gaussianForwardCore j ρ χ L W) := by
  have hU : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  have ha : ContDiffOn ℝ ∞ (fun η => gaussianForwardAmplitude j (W, η))
      {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    (contDiffOn_gaussianForwardAmplitude j).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply contDiff_iff_contDiffAt.mpr
  intro η
  by_cases hη : η ∈ tsupport ρ
  · exact (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffAt.mul
      ((ha.mul (contDiffOn_sourceGaussian W hL) η (hpos η hη)).contDiffAt (hU.mem_nhds (hpos η hη)))
  · exact contDiffAt_const.congr_of_eventuallyEq (gaussianForwardCore_zero_near j χ L W hη)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardCore_jets {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianForwardCore j ρ χ L W) η‖ ≤ C * L ^ ((n : ℝ) / 2) := by
  have hU : IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_gaussianFrequencyK.comp continuous_snd)
  have hV : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) continuous_gaussianFrequencyK
  obtain ⟨A, hA, ha⟩ := compact_local_family_spatial_jets
    (isCompact_closedBall (0 : TransverseSpace d) w₀) hcρ hU
    (fun p hp => hpos p.2 hp.2) (contDiffOn_gaussianForwardAmplitude j) N
  obtain ⟨B, hB, hb⟩ := uniform_gaussian_phase_jets hcρ hpos w₀ N
  obtain ⟨D, hD, hd⟩ := radialAngularCutoff_jets hρ hcρ hχ hcχ hpos N
  let E := 2 ^ N * A * B
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨2 ^ N * D * E, by positivity, ?_⟩
  intro W hW L hL n hn η
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hL0 : 0 ≤ L := by linarith
  by_cases hη : η ∈ tsupport ρ
  · have ha' : ContDiffOn ℝ ∞ (fun ξ => gaussianForwardAmplitude j (W, ξ))
        {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
      (contDiffOn_gaussianForwardAmplitude j).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
    let f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ := fun ξ => gaussianForwardAmplitude j (W, ξ) * Complex.exp
      (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))
    have hf : ContDiffOn ℝ ∞ f {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
      ha'.mul (contDiffOn_sourceGaussian W hL0)
    have hfb : ∀ q ≤ n, ‖iteratedFDeriv ℝ q f η‖ ≤ E * Real.sqrt L ^ q := by
      intro q hq
      have hbg : ∀ i ≤ q, ‖iteratedFDeriv ℝ i (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
          (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
          B * Real.sqrt L ^ i := by
        intro i hi
        rw [sqrt_pow_eq_half_rpow hL0]
        exact hb W hW η hη L hL i ((hi.trans hq).trans hn)
      have hh := local_scaled_product_jets hV ha' (contDiffOn_sourceGaussian W hL0)
        hA hB (Real.sqrt_nonneg L) (hpos η hη) q
        (fun i hi => (ha W (by simpa using hW) η hη i ((hi.trans hq).trans hn)).trans
          (le_mul_of_one_le_right hA (one_le_pow₀ hs)))
        hbg
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hq.trans hn)) hA) hB)
        (pow_nonneg (Real.sqrt_nonneg L) q))
    have hh := local_scaled_product_jets hV
      (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffOn hf hD hE (Real.sqrt_nonneg L)
      (hpos η hη) n (fun i hi => hd _ hs i (hi.trans hn) η) hfb
    have hh' := hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hD) hE)
      (pow_nonneg (Real.sqrt_nonneg L) n))
    have he : (fun ξ => radialAngularCutoff ρ χ (Real.sqrt L) ξ * f ξ) =
        gaussianForwardCore j ρ χ L W := by
      funext ξ
      rfl
    rw [he, sqrt_pow_eq_half_rpow hL0] at hh'
    exact hh'
  · rw [((gaussianForwardCore_zero_near j χ L W hη).iteratedFDeriv ℝ n).self_of_nhds]
    simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
    positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianForwardSymbol {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) • gaussianForwardCore j ρ χ L W

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardSymbol_jets {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianForwardSymbol j ρ χ h L W) η‖ ≤
        C * (h ^ d)⁻¹ * L ^ (((n : ℝ) - d) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardCore_jets j hρ hcρ hχ hcχ hpos w₀ N
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL n hn η
  have hL0 : 0 ≤ L := by linarith
  have hfac : 0 ≤ (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2) := by positivity
  have he : L ^ (-(d : ℝ) / 2) * L ^ ((n : ℝ) / 2) =
      L ^ (((n : ℝ) - d) / 2) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    congr 1
    ring
  unfold gaussianForwardSymbol
  rw [iteratedFDeriv_const_smul_apply
    ((contDiff_gaussianForwardCore j hρ hχ hpos hL0 W).of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc
    _ ≤ ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hc W hW L hL n hn η) hfac
    _ = C * (h ^ d)⁻¹ * L ^ (((n : ℝ) - d) / 2) := by
      rw [show ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) =
        C * (h ^ d)⁻¹ * (L ^ (-(d : ℝ) / 2) * L ^ ((n : ℝ) / 2)) by ring, he]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0361

noncomputable section WrapFile0496
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_gaussianPositiveRegion {d : ℕ} :
    IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2 ∧ 0 < gaussianB0 p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hk : {q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK q.2} ∈ 𝓝 p :=
    (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_gaussianFrequencyK.comp continuous_snd)).mem_nhds hp.1
  have hb : {q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianB0 q} ∈ 𝓝 p :=
    (contDiffAt_gaussianB0 hp.1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp.2)
  exact inter_mem hk hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianInverseCore {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianInverseAmplitude (W, η) * Complex.exp
      ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianInverseCore_zero_near {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : η ∉ tsupport ρ) : gaussianInverseCore ρ χ L W =ᶠ[𝓝 η] 0 := by
  filter_upwards [radialAngularCutoff_zero_near χ (Real.sqrt L) hη] with ξ hξ
  simp [gaussianInverseCore, hξ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_gaussianInverseCore {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (W : TransverseSpace d) (hW : ‖W‖ ≤ 1) : ContDiff ℝ ∞ (gaussianInverseCore ρ χ L W) := by
  have hV : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η)} :=
    isOpen_gaussianPositiveRegion.preimage (continuous_const.prodMk continuous_id)
  have ha : ContDiffOn ℝ ∞ (fun η => gaussianInverseAmplitude (W, η))
      {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η)} :=
    contDiffOn_gaussianInverseAmplitude.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply contDiff_iff_contDiffAt.mpr
  intro η
  by_cases hη : η ∈ tsupport ρ
  · have hh : 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η) :=
      ⟨hpos η hη, gaussianB0_pos_of_small hW (hv η hη)⟩
    exact (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffAt.mul
      ((ha.mul ((contDiffOn_sourceInverseGaussian W hL).mono (fun _ h => h.1)) η hh).contDiffAt
        (hV.mem_nhds hh))
  · exact contDiffAt_const.congr_of_eventuallyEq (gaussianInverseCore_zero_near χ L W hη)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianInverseCore_jets {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ closedBall 0 Rχ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianInverseCore ρ χ L W) η‖ ≤ C * L ^ ((n : ℝ) / 2) := by
  obtain ⟨A, hA, ha⟩ := compact_local_family_spatial_jets
    (isCompact_closedBall (0 : TransverseSpace d) 1) hcρ isOpen_gaussianPositiveRegion
    (fun p hp => ⟨hpos p.2 hp.2, gaussianB0_pos_of_small (by simpa using hp.1) (hv p.2 hp.2)⟩)
    contDiffOn_gaussianInverseAmplitude N
  obtain ⟨B, hB, hb⟩ := uniform_inverse_gaussian_phase_jets hcρ hpos 1 (RW + Rχ) N
  obtain ⟨D, hD, hd⟩ := radialAngularCutoff_jets hρ hcρ hχ hcχ hpos N
  let E := 2 ^ N * A * B
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨2 ^ N * D * E, by positivity, ?_⟩
  intro W hW L hL hRW n hn η
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hL0 : 0 ≤ L := by linarith
  by_cases hη : η ∈ tsupport ρ
  · by_cases hactive : ‖Real.sqrt L • gaussianVelocity η‖ ≤ Rχ
    · have hpatch : Real.sqrt L * ‖W - gaussianVelocity η‖ ≤ RW + Rχ := by
        have hactive' : Real.sqrt L * ‖gaussianVelocity η‖ ≤ Rχ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L)] using hactive
        calc
          _ ≤ Real.sqrt L * (‖W‖ + ‖gaussianVelocity η‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg L)
          _ ≤ RW + Rχ := by nlinarith
      have hV : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} :=
        isOpen_gaussianPositiveRegion.preimage (continuous_const.prodMk continuous_id)
      have ha' : ContDiffOn ℝ ∞ (fun ξ => gaussianInverseAmplitude (W, ξ))
          {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} :=
        contDiffOn_gaussianInverseAmplitude.comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
      have hg := (contDiffOn_sourceInverseGaussian W hL0).mono
        (show {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} ⊆
          {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} from fun _ h => h.1)
      have hηV : 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η) :=
        ⟨hpos η hη, gaussianB0_pos_of_small hW (hv η hη)⟩
      let f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ := fun ξ => gaussianInverseAmplitude (W, ξ) * Complex.exp
        ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))
      have hf : ContDiffOn ℝ ∞ f {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} :=
        ha'.mul hg
      have hfb : ∀ q ≤ n, ‖iteratedFDeriv ℝ q f η‖ ≤ E * Real.sqrt L ^ q := by
        intro q hq
        have hbg : ∀ i ≤ q, ‖iteratedFDeriv ℝ i (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
            ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
            B * Real.sqrt L ^ i := by
          intro i hi
          rw [sqrt_pow_eq_half_rpow hL0]
          exact hb W hW η hη L hL hpatch i ((hi.trans hq).trans hn)
        have hh := local_scaled_product_jets hV ha' hg hA hB (Real.sqrt_nonneg L) hηV q
          (fun i hi => (ha W (by simpa using hW) η hη i ((hi.trans hq).trans hn)).trans
            (le_mul_of_one_le_right hA (one_le_pow₀ hs)))
          hbg
        exact hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hq.trans hn)) hA) hB)
          (pow_nonneg (Real.sqrt_nonneg L) q))
      have hh := local_scaled_product_jets hV
        (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffOn hf hD hE (Real.sqrt_nonneg L)
        hηV n (fun i hi => hd _ hs i (hi.trans hn) η) hfb
      have hh' := hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hD) hE)
        (pow_nonneg (Real.sqrt_nonneg L) n))
      have he : (fun ξ => radialAngularCutoff ρ χ (Real.sqrt L) ξ * f ξ) =
          gaussianInverseCore ρ χ L W := by
        funext ξ
        rfl
      rw [he, sqrt_pow_eq_half_rpow hL0] at hh'
      exact hh'
    · have hz : gaussianInverseCore ρ χ L W =ᶠ[𝓝 η] 0 := by
        filter_upwards [radialAngularCutoff_zero_near_large_velocity ρ hsupp
          (hpos η hη) (lt_of_not_ge hactive)] with ξ hξ
        simp [gaussianInverseCore, hξ]
      rw [(hz.iteratedFDeriv ℝ n).self_of_nhds]
      simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
      positivity
  · rw [((gaussianInverseCore_zero_near χ L W hη).iteratedFDeriv ℝ n).self_of_nhds]
    simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
    positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianInverseSymbol {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  (h ^ d * L ^ ((d : ℝ) / 2)) • gaussianInverseCore ρ χ L W

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianInverseSymbol_jets {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ closedBall 0 Rχ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW →
      ∀ n ≤ N, ∀ η, ‖iteratedFDeriv ℝ n (gaussianInverseSymbol ρ χ h L W) η‖ ≤
        C * h ^ d * L ^ (((n : ℝ) + d) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussianInverseCore_jets hρ hcρ hχ hcχ hpos hv Rχ RW hsupp N
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL hRW n hn η
  have hL0 : 0 ≤ L := by linarith
  have hfac : 0 ≤ h ^ d * L ^ ((d : ℝ) / 2) := by positivity
  have he : L ^ ((d : ℝ) / 2) * L ^ ((n : ℝ) / 2) =
      L ^ (((n : ℝ) + d) / 2) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    congr 1
    ring
  unfold gaussianInverseSymbol
  rw [iteratedFDeriv_const_smul_apply
    ((contDiff_gaussianInverseCore hρ hχ hpos hv hL0 W hW).of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc
    _ ≤ (h ^ d * L ^ ((d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hc W hW L hL hRW n hn η) hfac
    _ = C * h ^ d * L ^ (((n : ℝ) + d) / 2) := by
      rw [show (h ^ d * L ^ ((d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) =
        C * h ^ d * (L ^ ((d : ℝ) / 2) * L ^ ((n : ℝ) / 2)) by ring, he]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0496

noncomputable section WrapFile0497
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_prefactor_normalization (d : ℕ) {k h L : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hL : 0 < L) :
    (k / (h * (h * L))) ^ ((d : ℝ) / 2) =
      (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2) * k ^ ((d : ℝ) / 2) := by
  have hhalf : h ^ ((d : ℝ) / 2) * h ^ ((d : ℝ) / 2) = h ^ d := by
    rw [← Real.rpow_add hh, show (d : ℝ) / 2 + d / 2 = d by ring, Real.rpow_natCast]
  rw [Real.div_rpow hk (by positivity), Real.mul_rpow hh.le (by positivity),
    Real.mul_rpow hh.le hL.le, ← mul_assoc, hhalf,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hL.le]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_forward_inverse_amplitude {d : ℕ} {W : TransverseSpace d}
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hk : 0 < gaussianFrequencyK η) (hb : gaussianB0 (W, η) ≠ 0) :
    gaussianForwardAmplitude 0 (W, η) * gaussianInverseAmplitude (W, η) = 1 := by
  have hp : gaussianFrequencyK η ^ ((d : ℝ) / 2) *
      gaussianFrequencyK η ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hk, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  simp only [gaussianForwardAmplitude, gaussianInverseAmplitude, gaussianB, ↓reduceIte,
    ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  calc
    _ = (gaussianB0 (W, η) * (gaussianB0 (W, η))⁻¹) *
        (gaussianFrequencyK η ^ ((d : ℝ) / 2) * gaussianFrequencyK η ^ (-(d : ℝ) / 2)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hb, hp, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_inverse_prefactor_normalization (d : ℕ) {k h L : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hL : 0 < L) :
    (k / (h * (h * L))) ^ (-(d : ℝ) / 2) =
      h ^ d * L ^ ((d : ℝ) / 2) * k ^ (-(d : ℝ) / 2) := by
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg (div_nonneg hk (by positivity)), gaussian_prefactor_normalization d hk hh hL]
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hL.le, Real.rpow_neg hk]
  simp only [mul_inv_rev, inv_inv]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardSymbol_eq_source {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (hk : 0 ≤ gaussianFrequencyK η) :
    gaussianForwardSymbol j ρ χ h L W η =
      radialAngularCutoff ρ χ (Real.sqrt L) η * (gaussianB j (W, η) : ℂ) *
        ((gaussianFrequencyK η / (h * (h * L))) ^ ((d : ℝ) / 2) : ℝ) *
        Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  rw [gaussian_prefactor_normalization d hk hh hL]
  simp only [gaussianForwardSymbol, Pi.smul_apply, Complex.real_smul,
    gaussianForwardCore, gaussianForwardAmplitude]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianInverseSymbol_eq_source {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (hk : 0 ≤ gaussianFrequencyK η) :
    gaussianInverseSymbol ρ χ h L W η =
      radialAngularCutoff ρ χ (Real.sqrt L) η * ((gaussianB0 (W, η))⁻¹ : ℝ) *
        ((gaussianFrequencyK η / (h * (h * L))) ^ (-(d : ℝ) / 2) : ℝ) *
        Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  rw [gaussian_inverse_prefactor_normalization d hk hh hL]
  simp only [gaussianInverseSymbol, Pi.smul_apply, Complex.real_smul,
    gaussianInverseCore, gaussianInverseAmplitude]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_normalization_cancel (d : ℕ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (h ^ d * L ^ ((d : ℝ) / 2)) = 1 := by
  have hp : L ^ (-(d : ℝ) / 2) * L ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hL, show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
  calc
    _ = ((h ^ d)⁻¹ * h ^ d) * (L ^ (-(d : ℝ) / 2) * L ^ ((d : ℝ) / 2)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), hp, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_symbols_recover {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hk : 0 < gaussianFrequencyK η) (hb : gaussianB0 (W, η) ≠ 0) :
    gaussianForwardSymbol 0 ρ χ h L W η * gaussianInverseSymbol ρ χ h L W η =
      (radialAngularCutoff ρ χ (Real.sqrt L) η) ^ 2 := by
  have he : Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) *
      Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  simp only [gaussianForwardSymbol, gaussianInverseSymbol, Pi.smul_apply,
    Complex.real_smul, gaussianForwardCore, gaussianInverseCore]
  calc
    _ = (((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (h ^ d * L ^ ((d : ℝ) / 2)) : ℝ) *
        (radialAngularCutoff ρ χ (Real.sqrt L) η) ^ 2 *
        (gaussianForwardAmplitude 0 (W, η) * gaussianInverseAmplitude (W, η)) *
        (Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) *
          Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ))) := by
      push_cast
      ring
    _ = _ := by rw [gaussian_normalization_cancel d hh hL,
      gaussian_forward_inverse_amplitude hk hb, he]; simp

end OAI.Analysis.PDE.Concentration
end
end WrapFile0497

noncomputable section WrapFile0771
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_complex_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, f x = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf, hfr, hfs, hfe⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo hK.isClosed hKV
  have he : tsupport (fun x => (f x : ℂ)) = closure V := by
    unfold tsupport
    congr 1
    ext x
    simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using
      (iff_of_eq (congrArg (x ∈ ·) hfs))
  refine ⟨fun x => (f x : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp hf
  · change IsCompact (tsupport (fun x => (f x : ℂ)))
    rw [he]
    exact hVc
  · exact he ▸ hVU
  · intro x hx
    dsimp only
    rw [(hfe x).mp hx]
    simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_sector_cutoffs {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (R : ℝ) (_ : 0 ≤ R) :
    ∃ (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) ∧
      (∀ η ∈ K, ρ η = 1) ∧
      (∀ W : TransverseSpace d, ‖W‖ ≤ Real.sqrt 12 * R → χ W = 1) := by
  obtain ⟨ρ, hρ, hcρ, hpρ, heρ⟩ := exists_compact_complex_cutoff hK
    (isOpen_lt (continuous_const : Continuous fun _ => (0 : ℝ)) continuous_gaussianFrequencyK) hpos
  obtain ⟨χ, hχ, hcχ, hpχ, heχ⟩ := exists_compact_complex_cutoff
    (isCompact_closedBall (0 : TransverseSpace d) (Real.sqrt 12 * R))
    (isOpen_ball : IsOpen (ball (0 : TransverseSpace d) (Real.sqrt 12 * R + 1)))
    (closedBall_subset_ball (by linarith))
  refine ⟨ρ, χ, hρ, hcρ, hχ, hcχ, hpρ, heρ, ?_⟩
  intro W hW
  exact heχ W (by simpa only [mem_closedBall, dist_zero_right] using hW)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_sector_cutoff_eq_one {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} {R L ℓ : ℝ} (_ : 0 ≤ R) (_ : 0 < L)
    (_ : 0 ≤ ℓ) (hu : ℓ ≤ 12 * L)
    (hχ : ∀ W : TransverseSpace d, ‖W‖ ≤ Real.sqrt 12 * R → χ W = 1)
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hρ : ρ η = 1) (hv : Real.sqrt L * ‖gaussianVelocity η‖ ≤ R) :
    radialAngularCutoff ρ χ (Real.sqrt ℓ) η = 1 := by
  have hs : Real.sqrt ℓ ≤ Real.sqrt 12 * Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_le_sqrt hu
  have hb : ‖Real.sqrt ℓ • gaussianVelocity η‖ ≤ Real.sqrt 12 * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt 12 * Real.sqrt L) * ‖gaussianVelocity η‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = Real.sqrt 12 * (Real.sqrt L * ‖gaussianVelocity η‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
  simp only [radialAngularCutoff, hρ, hχ _ hb, mul_one]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0771
